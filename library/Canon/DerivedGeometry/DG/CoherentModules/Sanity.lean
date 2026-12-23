import Canon.AlgebraicTopology.Quasicategory.IndCompletion.Sanity
import Canon.DerivedGeometry.DG.Coherent.Sanity
import Canon.DerivedGeometry.DG.CoherentModules
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.DG.SingularSupport.Sanity
import Canon.Lemmas.DerivedGeometry.DGExamples.GroundFree
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.DerivedGeometry.DGModule.PartPresheaves
import Canon.Lemmas.DerivedGeometry.DGModule.TruncationCone
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.InfinityCat.Filtered.IndLeftExact
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for coherent modules over one algebra

Over the ground ring a free module is coherent exactly when it has finitely many generators,
connective exactly when none has negative degree and coconnective exactly when none has positive
degree; the coherent subcategory has exactly the coherent modules as objects, in every degree, and
all maps between them, with their homotopies, and so have the ind-coherent sheaves among the
presheaves.
The cone of an identity is connective, coconnective and coherent, whatever the degrees of its
chains; the residue field of `ℚ[ε]`, `|ε| = 1`, is coherent and in the heart, and not perfect.
The ind-coherent sheaves contain the coherent modules, are closed under small filtered colimits, and
take finite colimits of coherent modules to limits of spaces.  The free module on one generator in
each degree is one that no coherent module represents.
-/

namespace DerivedGeometry.CoherentModulesSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat DGExamples

variable (k : Type u) [CommRing k] {ι : Type u} (deg : ι → ℤ)

/-- The ground ring, as a semifree algebra. -/
noncomputable abbrev ground : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩

/-- The free module over the ground ring, as an object of the modules. -/
noncomputable abbrev freeObject : (moduleCategory (ground k)) _⦋0⦌ :=
  moduleObject (ground k) (groundFree k deg)

/-- A free module over the ground ring is coherent exactly when it has finitely many
generators. -/
theorem freeObject_mem_coherent_iff [Nontrivial k] :
    freeObject k deg ∈ coherentModuleObjects (ground k) ↔ Finite ι :=
  ⟨fun h => (groundFree_isCoherent_iff k deg).1 (h (0 : Fin 1)),
    fun h _ => (groundFree_isCoherent_iff k deg).2 h⟩

/-- A free module over the ground ring is connective exactly when no generator has negative
degree. -/
theorem freeObject_mem_connective_iff [Nontrivial k] :
    freeObject k deg ∈ connectiveModuleObjects (ground k) ↔ ∀ i, 0 ≤ deg i := by
  refine ⟨fun h i => ?_, fun h _ n hn => (groundFree_homologyVanishes_iff k deg n).2
    fun i hi => absurd (h i) (by omega)⟩
  by_contra hi
  exact (groundFree_homologyVanishes_iff k deg _).1 (h (0 : Fin 1) (deg i) (by omega)) i rfl

/-- A free module over the ground ring is coconnective exactly when no generator has positive
degree. -/
theorem freeObject_mem_coconnective_iff [Nontrivial k] :
    freeObject k deg ∈ coconnectiveModuleObjects (ground k) ↔ ∀ i, deg i ≤ 0 := by
  refine ⟨fun h i => ?_, fun h _ n hn => (groundFree_homologyVanishes_iff k deg n).2
    fun i hi => absurd (h i) (by omega)⟩
  by_contra hi
  exact (groundFree_homologyVanishes_iff k deg _).1 (h (0 : Fin 1) (deg i) (by omega)) i rfl

/-- The heart consists of the modules both connective and coconnective. -/
theorem heartObjects_eq_inter (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    heartObjects R = connectiveModuleObjects R ∩ coconnectiveModuleObjects R :=
  Set.ext fun _ => ⟨fun h => ⟨fun a i hi => h a i hi.ne, fun a i hi => h a i hi.ne'⟩,
    fun h a i hi => hi.lt_or_gt.elim (h.1 a i) (h.2 a i)⟩

/-- One free generator in each degree gives a module with finitely generated homology in each
degree that is not coherent. -/
theorem unbounded_not_coherent :
    (∀ n, (groundFree ℚ fun m : ℤ => m).toDGModule.HasFiniteHomology n) ∧
      freeObject ℚ (fun m : ℤ => m) ∉ coherentModuleObjects (ground ℚ) :=
  ⟨fun n => (groundFree_hasFiniteHomology_iff ℚ (fun m : ℤ => m) n).2
      (Set.finite_singleton n),
    fun h => not_finite_iff_infinite.2 Int.infinite ((freeObject_mem_coherent_iff ℚ _).1 h)⟩

/-- Infinitely many generators in degree zero give a module in the heart that is not coherent. -/
theorem infinite_not_coherent :
    freeObject ℚ (fun _ : ℕ => 0) ∈ heartObjects (ground ℚ) ∧
      freeObject ℚ (fun _ : ℕ => 0) ∉ coherentModuleObjects (ground ℚ) := by
  refine ⟨?_, fun h => not_finite_iff_infinite.2 inferInstance
    ((freeObject_mem_coherent_iff ℚ _).1 h)⟩
  rw [heartObjects_eq_inter]
  exact ⟨(freeObject_mem_connective_iff ℚ _).2 fun _ => le_rfl,
    (freeObject_mem_coconnective_iff ℚ _).2 fun _ => le_rfl⟩

/-- The objects of the subcategory of coherent modules are the coherent modules: finitely many
generators, in any degrees, give one, and infinitely many do not. -/
theorem free_mem_coherentModules_iff {k : Type u} [CommRing k] [Nontrivial k] {ι : Type u}
    (deg : ι → ℤ) :
    (∃ x : (coherentModules ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩) _⦋0⦌,
      (coherentModulesIncl ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩).app _ x =
        moduleObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
          (SemifreeModule.free (groundAlgebra k).obj deg)) ↔ Finite ι := by
  rw [← freeObject_mem_coherent_iff k deg]
  constructor
  · rintro ⟨x, hx⟩
    have h := x.2 (𝟙 ⦋0⦌)
    rw [op_id, CategoryTheory.Functor.map_id_apply] at h
    exact Set.mem_of_eq_of_mem hx.symm h
  · intro h
    refine ⟨⟨freeObject k deg, fun v => ?_⟩, rfl⟩
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    exact h

/-- The algebra itself is coherent, connective and coconnective over the ground ring. -/
theorem unitObject_ground [Nontrivial k] :
    unitObject (ground k) ∈ coherentModuleObjects (ground k) ∧
      unitObject (ground k) ∈ connectiveModuleObjects (ground k) ∧
        unitObject (ground k) ∈ coconnectiveModuleObjects (ground k) :=
  ⟨(freeObject_mem_coherent_iff k (fun _ : PUnit.{u + 1} => (0 : ℤ))).2 inferInstance,
    (freeObject_mem_connective_iff k (fun _ : PUnit.{u + 1} => (0 : ℤ))).2 fun _ => le_rfl,
    (freeObject_mem_coconnective_iff k (fun _ : PUnit.{u + 1} => (0 : ℤ))).2 fun _ => le_rfl⟩

/-- Representable presheaves on the coherent modules are ind-coherent. -/
theorem indCoherentModules_representable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (F : (SSet.presheaves.{u} (coherentModules R : SSet.{u + 1})) _⦋0⦌)
    (hF : SSet.presheaves.IsRepresentable F) :
    F ∈ (indCoherentModules R).obj (op ⦋0⦌) :=
  SSet.IndCompletionSanity.mem_of_isRepresentable Cardinal.isRegular_aleph0 hF

/-- Some presheaf on the coherent modules is not ind-coherent. -/
theorem indCoherentModules_ne_presheaves (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ F : (SSet.presheaves.{u} (coherentModules R : SSet.{u + 1})) _⦋0⦌,
      F ∉ (indCoherentModules R).obj (op ⦋0⦌) :=
  SSet.IndCompletionSanity.exists_not_mem Cardinal.isRegular_aleph0

/-- One generator of degree `n` gives a connective module exactly when `0 ≤ n`. -/
theorem oneGenerator_connective_iff {k : Type u} [CommRing k] [Nontrivial k] (n : ℤ) :
    moduleObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
      (SemifreeModule.free (groundAlgebra k).obj fun _ : PUnit.{u + 1} => n) ∈
        connectiveModuleObjects ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ ↔ 0 ≤ n :=
  (freeObject_mem_connective_iff k fun _ : PUnit.{u + 1} => n).trans
    ⟨fun h => h ⟨⟩, fun h _ => h⟩

/-- One generator of degree `n` gives a coconnective module exactly when `n ≤ 0`. -/
theorem oneGenerator_coconnective_iff {k : Type u} [CommRing k] [Nontrivial k] (n : ℤ) :
    moduleObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
      (SemifreeModule.free (groundAlgebra k).obj fun _ : PUnit.{u + 1} => n) ∈
        coconnectiveModuleObjects ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ ↔ n ≤ 0 :=
  (freeObject_mem_coconnective_iff k fun _ : PUnit.{u + 1} => n).trans
    ⟨fun h => h ⟨⟩, fun h _ => h⟩

/-- Infinitely many generators in one degree do not give a coherent module. -/
theorem infiniteRank_not_coherent {k : Type u} [CommRing k] [Nontrivial k] :
    moduleObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
      (SemifreeModule.free (groundAlgebra k).obj fun _ : ULift.{u} ℕ => (0 : ℤ)) ∉
        coherentModuleObjects ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ :=
  fun h => not_finite_iff_infinite.2 inferInstance ((freeObject_mem_coherent_iff k _).1 h)

/-- A generator in every degree does not give a coherent module. -/
theorem allDegrees_not_coherent {k : Type u} [CommRing k] [Nontrivial k] :
    moduleObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩
      (SemifreeModule.free (groundAlgebra k).obj fun i : ULift.{u} ℤ => i.down) ∉
        coherentModuleObjects ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ :=
  fun h => not_finite_iff_infinite.2 inferInstance ((freeObject_mem_coherent_iff k _).1 h)

/-- The objects of the coherent modules are, under the inclusion, the coherent ones. -/
theorem range_coherentModulesIncl {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} :
    Set.range (fun x => (coherentModulesIncl R).app (op ⦋0⦌) x) = coherentModuleObjects R := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ (SSet.vertex_mem_fullSubcomplex_iff_pred _ y.1).1 y.2,
    fun h => ⟨⟨x, (SSet.vertex_mem_fullSubcomplex_iff_pred _ x).2 h⟩, rfl⟩⟩

/-- The inclusion of the coherent modules is full: an edge between coherent modules, such as that
of a chain map, is one of coherent modules. -/
theorem chainMapEdge_mem_coherentModules {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}
    (g : DGModule.homCycles P.toDGModule Q.toDGModule 0) (hP : P.toDGModule.IsCoherent)
    (hQ : Q.toDGModule.IsCoherent) :
    ∃ e : (coherentModules R) _⦋1⦌,
      (coherentModulesIncl R).app _ e = (chainMapEdge g).edge := by
  refine ⟨⟨(chainMapEdge g).edge, fun v => ?_⟩, rfl⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ i = v :=
    ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
      obtain rfl := Fin.fin_one_eq_zero a
      rfl))⟩
  fin_cases i
  · have hv : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
        obtain rfl := Fin.fin_one_eq_zero a
        rfl))
    refine Eq.mpr (congrArg (· ∈ coherentModuleObjects R) ?_)
      (show moduleObject R P ∈ coherentModuleObjects R from fun _ => hP)
    exact (congrArg (fun f => (moduleCategory R).map (Quiver.Hom.op f) (chainMapEdge g).edge)
      hv).trans (chainMapEdge g).src_eq
  · have hv : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => by
        obtain rfl := Fin.fin_one_eq_zero a
        rfl))
    refine Eq.mpr (congrArg (· ∈ coherentModuleObjects R) ?_)
      (show moduleObject R Q ∈ coherentModuleObjects R from fun _ => hQ)
    exact (congrArg (fun f => (moduleCategory R).map (Quiver.Hom.op f) (chainMapEdge g).edge)
      hv).trans (chainMapEdge g).tgt_eq

/-- The coherent modules are a full subcategory: a family of modules, with all the maps and
homotopies in it, is one of coherent modules, in one way, as soon as its members are coherent. -/
theorem existsUnique_coherentModulesIncl {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {T : SSet.{u + 1}} (f : T ⟶ moduleCategory R)
    (hf : ∀ t : T _⦋0⦌, f.app _ t ∈ coherentModuleObjects R) :
    ∃! g : T ⟶ coherentModules R, g ≫ coherentModulesIncl R = f := by
  have h := SSet.isFullInclusion_infinityCat_fullSubcomplex (coherentModuleObjects R)
  obtain ⟨g, hg⟩ := h.exists_lift f fun t => range_coherentModulesIncl.ge (hf t)
  have := h.mono
  exact ⟨g, hg, fun g' hg' => (cancel_mono (coherentModulesIncl R)).1 (hg'.trans hg.symm)⟩

/-- The ind-coherent sheaves are a full subcategory of the presheaves: a family of presheaves,
with all the maps and homotopies in it, is one of ind-coherent sheaves, in one way, as soon as its
members are ind-coherent. -/
theorem existsUnique_indCoherentModules {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {T : SSet.{u + 1}}
    (f : T ⟶ SSet.presheaves.{u} (coherentModules R))
    (hf : ∀ t : T _⦋0⦌, f.app _ t ∈ (indCoherentModules R).obj (op ⦋0⦌)) :
    ∃! g : T ⟶ (indCoherentModules R : SSet.{u + 1}), g ≫ (indCoherentModules R).ι = f := by
  obtain ⟨g, hg⟩ := (SSet.isFullInclusion_fullSubcomplex _).exists_lift f fun t => ⟨⟨_, hf t⟩, rfl⟩
  exact ⟨g, hg, fun g' hg' => (cancel_mono (indCoherentModules R).ι).1 (hg'.trans hg.symm)⟩

/-- The ind-coherent modules are closed under small filtered colimits of presheaves. -/
theorem indCoherent_coconeApex {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n))
    {p : K ⟶ SSet.presheaves.{u} (coherentModules R)} {c : (SSet.coconeSpace p) _⦋0⦌}
    (hf : SSet.IsCardinalFiltered Cardinal.aleph0.{u} K) (hc : SSet.IsColimitCocone c)
    (hp : ∀ a : K _⦋0⦌, p.app _ a ∈ (indCoherentModules R).obj (op ⦋0⦌)) :
    SSet.coconeApex c ∈ (indCoherentModules R).obj (op ⦋0⦌) :=
  SSet.IndCompletionSanity.coconeApex_mem Cardinal.isRegular_aleph0 hK hf hc hp

/-- Ind-coherent sheaves are left exact: as presheaves of spaces on the coherent modules they take
finite colimits, such as cofibre sequences, to limits. -/
theorem indCoherent_isLeftExact {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {F : (SSet.presheaves.{u} (coherentModules R)) _⦋0⦌}
    (hF : F ∈ (indCoherentModules R).obj (op ⦋0⦌)) : SSet.IsLeftExact (SSet.homOfVertex F) :=
  have := quasicategory_moduleCategory R
  have : SSet.Quasicategory (coherentModules R) := quasicategory_fullSubcomplex _
  SSet.presheaves.isLeftExact_of_mem_indCategory hF

/-- The cone of an identity, whose chains may lie in any degrees, is connective, coconnective
and coherent: only the homology counts. -/
theorem cone_id_mem {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (P : SemifreeModule R.1.obj) :
    moduleObject R (SemifreeModule.cone (𝟙 P.toDGModule)) ∈ connectiveModuleObjects R ∧
      moduleObject R (SemifreeModule.cone (𝟙 P.toDGModule)) ∈ coconnectiveModuleObjects R ∧
        moduleObject R (SemifreeModule.cone (𝟙 P.toDGModule)) ∈ coherentModuleObjects R := by
  have h : ∀ n, (SemifreeModule.cone (𝟙 P.toDGModule)).toDGModule.HomologyVanishes n := fun n =>
    SemifreeModule.homologyVanishes_cone_of_bijOn (𝟙 P.toDGModule)
      (fun y hy => ⟨y, hy, by
        show y - y ∈ _
        rw [sub_self]
        exact zero_mem _⟩) fun x _ hx => hx
  exact ⟨fun _ n _ => h n, fun _ n _ => h n,
    fun _ => ⟨⟨0, 0, fun n _ => h n⟩, fun n => ⟨∅, (Finset.coe_empty).trans_subset (Set.empty_subset _),
      le_sup_of_le_right (h n)⟩⟩⟩

/-- The residue field of `ℚ[ε]` with `|ε| = 1`, whose resolution has generators in all even
degrees at least zero, is coherent, connective and coconnective, and it is not perfect. -/
theorem residueField_coherent_not_perfect :
    moduleObject ⟨closedOddDual, isSemifree_closedOddDual⟩ OddResidueField.residueField ∈
        coherentModuleObjects ⟨closedOddDual, isSemifree_closedOddDual⟩ ∧
      moduleObject ⟨closedOddDual, isSemifree_closedOddDual⟩ OddResidueField.residueField ∈
        connectiveModuleObjects ⟨closedOddDual, isSemifree_closedOddDual⟩ ∧
      moduleObject ⟨closedOddDual, isSemifree_closedOddDual⟩ OddResidueField.residueField ∈
        coconnectiveModuleObjects ⟨closedOddDual, isSemifree_closedOddDual⟩ ∧
      ¬ OddResidueField.residueField.toDGModule.IsPerfect :=
  ⟨fun _ => OddResidueField.isCoherent_residueField,
    fun _ _ hn => OddResidueField.homologyVanishes_residueField hn.ne,
    fun _ _ hn => OddResidueField.homologyVanishes_residueField hn.ne',
    fun h => DG.SingularSupportSanity.not_singularSupport_residueField_subset
      (haveI := OddResidueField.isNoetherianRing_zeroHomology
      (DG.isCoherent_and_singularSupport_subset_iff.2
        (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
          OddResidueField.isCoherent_self h)).2)⟩

/-- The notion of the source.  When `H₀(R)` is Noetherian, as it is for `R` almost of finite type, a
module is coherent exactly when it is bounded with coherent homology: its homology lives in finitely
many degrees, and each homology module is finitely generated over `H₀(R)` with all finitely generated
submodules finitely presented. -/
theorem moduleObject_mem_coherent_iff_coherent_homology {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} [IsNoetherianRing R.1.zeroHomology]
    (P : SemifreeModule R.1.obj) :
    moduleObject R P ∈ coherentModuleObjects R ↔
      (∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (P.toDGModule.homology n)) ∧
        ∀ n, Module.Finite R.1.zeroHomology (P.toDGModule.homology n) ∧
          ∀ L : Submodule R.1.zeroHomology (P.toDGModule.homology n), L.FG →
            Module.FinitePresentation R.1.zeroHomology L :=
  Iff.trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
    (DGModule.CoherentSanity.isCoherent_iff_coherent_homology P.toDGModule)

/-- Shifts of coherent modules are coherent, and over a Noetherian `H₀(R)` so are the cones of the
maps between them. -/
theorem shift_mem_and_cone_mem {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}
    (hP : moduleObject R P ∈ coherentModuleObjects R) :
    (∀ n, moduleObject R (P.shift n) ∈ coherentModuleObjects R) ∧
      ∀ (_ : IsNoetherianRing R.1.zeroHomology) (_ : moduleObject R Q ∈ coherentModuleObjects R)
        (f : P.toDGModule ⟶ Q.toDGModule),
        moduleObject R (SemifreeModule.cone f) ∈ coherentModuleObjects R :=
  have hP' : P.toDGModule.IsCoherent := hP (0 : Fin 1)
  ⟨fun n _ => SemifreeModule.isCoherent_shift hP' n, fun _ hQ f _ =>
    SemifreeModule.isCoherent_cone f hP' (hQ (0 : Fin 1))⟩

/-- The ind-coherent sheaves have a zero object: the constant presheaf at the point, which the
coherent module without generators represents. -/
theorem pointPresheaf_mem_indCoherentModules {F : Type u} [Field F]
    (R : {R : CommDGAlgCat.{u} F // IsSemifree R}) :
    SSet.IndCompletionSanity.pointPresheaf (coherentModules R : SSet.{u + 1}) ∈
      (indCoherentModules R).obj (op ⦋0⦌) := by
  refine SSet.IndCompletionSanity.mem_of_isRepresentable Cardinal.isRegular_aleph0
    ((SSet.IndCompletionSanity.isRepresentable_pointPresheaf_iff _).2 ?_)
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun i : PEmpty.{u + 1} => (i.elim : SemifreeModule R.1.obj)
  have : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hZ0 : ∀ x : Z.toDGModule.carrier, x = 0 := fun x =>
    Finsupp.ext fun i => isEmptyElim (α := Z.basis) i
  have hZ : Z.toDGModule.IsCoherent :=
    ⟨⟨0, 0, fun n _ x _ => by rw [hZ0 x]; exact zero_mem _⟩,
      fun n => ⟨∅, Finset.coe_empty.trans_subset (Set.empty_subset _),
        fun x _ => by rw [hZ0 x]; exact zero_mem _⟩⟩
  let z : (coherentModules R : SSet.{u + 1}) _⦋0⦌ :=
    ⟨moduleObject R Z, (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2 fun _ => hZ⟩
  refine ⟨_, (SSet.isHomTerminal_iff_isHomInitial_op _ z).1 ?_⟩
  exact ((SSet.isFullInclusion_fullSubcomplex _).isHomTerminal_of_app (a := z)
    (isZeroVertex_moduleObject_of_isEmpty Z).2)

/-- A coherent module, through the maps into it, is an ind-coherent sheaf. -/
theorem coherentModule_mem_indCoherentModules {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P : SemifreeModule R.1.obj}
    (hP : moduleObject R P ∈ coherentModuleObjects R) :
    (partPresheaves R (coherentModuleObjects R)).app _ (moduleObject R P) ∈
      (indCoherentModules R).obj (op ⦋0⦌) :=
  indCoherentModules_representable k R _ (isRepresentable_partPresheaves hP)

/-- Not all ind-coherent sheaves come from coherent modules: over a `ℚ`-algebra the free module on one
generator in each degree is a filtered colimit of coherent modules, and not represented by one. -/
theorem exists_indCoherent_not_isRepresentable {k : Type u} [CommRing k] [Nontrivial k]
    [Algebra ℚ k] :
    ∃ F ∈ (indCoherentModules ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩).obj (op ⦋0⦌),
      ¬ SSet.presheaves.IsRepresentable F := by
  have hb : ∀ n : ℕ, moduleObject (ground k) ((SemifreeModule.unit _).shift n) ∈
      coherentModuleObjects (ground k) := fun n =>
    (shift_mem_and_cone_mem (Q := SemifreeModule.unit _) (unitObject_ground k).1).1 n
  let b (n : ℕ) : (coherentModules (ground k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, (SSet.vertex_mem_fullSubcomplex_iff_pred _ _).2 (hb n)⟩
  obtain ⟨K, hK, p, c, hf, hc, hp, hn⟩ := exists_isColimitCocone_not_subsingleton (b := b)
    (fun _ => rfl) (fun n => (freeObject_mem_coherent_iff k _).2 inferInstance)
    fun n h => (groundFree_homologyVanishes_iff k _ _).1 h PUnit.unit rfl
  refine ⟨SSet.coconeApex c, indCoherent_coconeApex hK hf hc fun a =>
    indCoherentModules_representable k _ _ (hp a), fun h => ?_⟩
  obtain ⟨n, hn'⟩ := exists_subsingleton_components_unitShift (b := b) (fun _ => rfl)
    (fun M hM => by
      obtain ⟨⟨_, m, hm⟩, -⟩ := hM (0 : Fin 1)
      exact ⟨m.toNat + 1, hm _ (Or.inr (by omega))⟩) h
  exact hn n hn'

end DerivedGeometry.CoherentModulesSanity
