import Canon.DerivedGeometry.DG.SingularSupport.Sanity
import Canon.DerivedGeometry.DG.SingularityLocus.Sanity
import Canon.DerivedGeometry.QCoh.Sanity
import Canon.DerivedGeometry.QuasiSmooth.Basic.Sanity
import Canon.DerivedGeometry.QuasiSmoothStack.Sanity
import Canon.DerivedGeometry.SmoothPoints.Sanity
import Canon.DerivedGeometry.SupportedCoherent
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.CoherentAffine
import Canon.Lemmas.DerivedGeometry.DG.FreeSection
import Canon.Lemmas.DerivedGeometry.DGExamples.OddQuasiSmooth
import Canon.Lemmas.DerivedGeometry.DGExamples.OddResidueCoherent
import Canon.Lemmas.DerivedGeometry.GroundModules
import Canon.Lemmas.DerivedGeometry.SingularSupport.PerfectSupport
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineConditions
import Canon.Lemmas.DerivedGeometry.SupportConditions.AffineIndCompletion
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedFibre
import Canon.Lemmas.DerivedGeometry.SupportConditions.DoubledSpec
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothSections
import Canon.Lemmas.DerivedGeometry.SupportConditions.TwistMembership
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.CellFiniteness
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.FiniteHomology

/-!
# Tests for coherent sheaves with prescribed singular support

* A support condition is known from the subsets that it cuts out on the affines smooth over `Y`.
  Subsets of the singularities of these affines come from one precisely when they correspond along
  smooth maps, which not all do.  Over an Artin stack with affine diagonal these are all affines
  smooth over it.  On a quasi-smooth affine the support conditions are the subsets of the spectrum
  of its singularity ring.
* With the whole spectrum as the support condition the condition on a module is coherence; it
  grows with the subset.
* Over the ground ring the zero module is coherent with any support, the ground ring is not
  coherent with empty support, and a free module of infinite rank is coherent with no support.
* Over the point the corresponding objects of the family of supported modules do, and do not, lie
  in it; the family has coherent modules with support in `N` as its objects.
* A sheaf lies in `Coh_N` exactly when its values at the smooth points do, which over an Artin stack
  with affine diagonal are all affines smooth over it; restriction takes a sheaf to that value; on a
  prestack without points every sheaf lies in it.
* The zero sheaf of any prestack is coherent with every support.  On the spectrum of the ground
  ring the structure sheaf is not supported in a condition that is empty at the identity, and
  the sum of countably many copies of it is supported in no condition.
* The objects of the family over an affine are the coherent modules over its algebra with support
  in the condition there: over `ℚ[ε]`, `|ε| = 1`, the residue field is one for the whole of the
  singularities and not for the zero section, and perfect modules are objects for the zero section.
  So a support condition is more than subsets of the affine schemes.
* The family has no map of modules over a map of smooth affines that is not smooth.
* On a quasi-smooth stack and for a conical closed subset of its singularities the family is a
  coCartesian fibration, whose coCartesian edges are base changes of modules and whose coCartesian
  sections are the coherent sheaves with that support; the derived zero loci of polynomials are
  examples.  On an affine the limit of the Ind-completions of its members is the Ind-completion of
  the coherent modules with that support.
* Perfect sheaves on a quasi-smooth stack are supported in the zero section; tensor products with
  them, and retracts, stay in `Coh_N`.  A sheaf on a quasi-smooth affine lies in `Coh_N` exactly
  when its module of global sections is coherent with support in `N`; so the residue field of
  `ℚ[ε]` gives a coherent sheaf that is not supported in the zero section.
* The torsors under a finite group form a quasi-smooth stack that is no scheme: there too the
  structure sheaf is supported in the zero section, and a free sheaf of infinite rank in nothing.
-/

namespace DerivedGeometry.SupportedCoherentSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  GroundModules

variable {k : Type u} [CommRing k]

/-- A larger subset allows more modules. -/
theorem isCoherentWithSupport_mono {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {N N' : Set (PrimeSpectrum (DG.SingularityRing R.1))} (hN : N ⊆ N')
    {v : (moduleFamily k) _⦋0⦌} (h : IsCoherentWithSupport R N v) :
    IsCoherentWithSupport R N' v := by
  obtain ⟨h, hv⟩ := h
  subst h
  exact ⟨rfl, fun a => ⟨(hv a).1, (hv a).2.trans hN⟩⟩

/-- With the whole spectrum the condition is coherence. -/
theorem isCoherentWithSupport_univ_iff {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {v : (moduleFamily k) _⦋0⦌} :
    IsCoherentWithSupport R Set.univ v ↔
      (tupleOf v).alg = R ∧ ∀ a, ((tupleOf v).obj a).toDGModule.IsCoherent := by
  refine ⟨fun ⟨h, hv⟩ => ⟨h, fun a => (hv a).1⟩, fun ⟨h, hv⟩ => ?_⟩
  subst h
  exact ⟨rfl, fun a => ⟨hv a, Set.subset_univ _⟩⟩

/-- Example: the zero module over the ground ring is coherent with empty support. -/
theorem isCoherentWithSupport_zero :
    IsCoherentWithSupport (ground k) ∅ (tupleVertex (freeTuple k PEmpty.{u + 1})) :=
  ⟨rfl, fun _ => ⟨isCoherent_zero k, (singularSupport_zero k).le⟩⟩

/-- The ground ring is not coherent with empty support: its identity has support. -/
theorem not_isCoherentWithSupport_line [Nontrivial k] :
    ¬ IsCoherentWithSupport (ground k) ∅ (tupleVertex (freeTuple k PUnit.{u + 1})) := by
  rintro ⟨_, h⟩
  obtain ⟨p, hp⟩ := singularSupport_line_nonempty k
  exact (h ⟨0, Nat.one_pos⟩).2 hp

/-- A free module of infinite rank is coherent with no support. -/
theorem not_isCoherentWithSupport_countable [Nontrivial k] :
    ¬ IsCoherentWithSupport (ground k) Set.univ (tupleVertex (freeTuple k (ULift.{u} ℕ))) :=
  fun ⟨_, h⟩ => not_isCoherent_countable k (h ⟨0, Nat.one_pos⟩).1

/-- The object of the family of modules over dg points given by a module over the point `Spec k`
at its identity point. -/
noncomputable def groundObject (ι : Type u) :
    (Prestack.modulesOverPoints (Prestack.Spec ((toAnimated k).app _
      (algebraVertex (ground k)))) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(Prestack.Spec.dgIdentityPoint (algebraVertex (ground k)), tupleVertex (freeTuple k ι)),
    by
      obtain ⟨h, h'⟩ := tupleVertex_mem (freeTuple k ι) rfl
      refine ⟨((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h).symm, ?_⟩
      exact (InfinityCat.vertex_mem_fibre_iff _ _ _).2
        ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 h')⟩

/-- A vertex of the family of supported modules is a coherent module with support in `N` over an
affine smooth over `Y`, and every such is one. -/
theorem mem_supportedModules_iff [Algebra ℚ k] (Y : Prestack k) (N : Prestack.SupportCondition Y)
    (z : (Prestack.modulesOverPoints Y : SSet.{u + 1}) _⦋0⦌) :
    z ∈ (Prestack.supportedModules Y N).obj (op ⦋0⦌) ↔
      ∃ hz : (Prestack.modulesOverPoints.proj Y).app _ z ∈
          (Prestack.smoothPoints Y).obj (op ⦋0⦌),
        IsCoherentWithSupport (algebraOf ((Prestack.smoothPoints.algebra Y).app _ ⟨_, hz⟩))
          (N ⟨_, hz⟩) ((Prestack.modulesOverPoints.module Y).app _ z) :=
  ⟨fun h => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h.2,
    fun h => ⟨h.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 h⟩⟩

/-- Example: at the identity point of `Spec k`, which is smooth, the zero module is in the family
for every support condition, and a free module of infinite rank is in it for none. -/
theorem groundObject_mem_supportedModules [Algebra ℚ k] [Nontrivial k]
    (N : Prestack.SupportCondition
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (ground k))))) :
    groundObject (k := k) PEmpty.{u + 1} ∈ (Prestack.supportedModules _ N).obj (op ⦋0⦌) ∧
      groundObject (k := k) (ULift.{u} ℕ) ∉ (Prestack.supportedModules _ N).obj (op ⦋0⦌) := by
  refine ⟨(mem_supportedModules_iff _ _ _).2
    ⟨SmoothPointsSanity.dgIdentityPoint_mem_smoothPoints _, ?_⟩, fun h => ?_⟩
  · exact isCoherentWithSupport_mono (Set.empty_subset _) isCoherentWithSupport_zero
  · obtain ⟨hz, hv⟩ := (mem_supportedModules_iff _ _ _).1 h
    exact not_isCoherentWithSupport_countable
      (isCoherentWithSupport_mono (Set.subset_univ _) hv)

/-- A sheaf lies in `Coh_N` exactly when its values at the affines smooth over `Y` are coherent
with support in `N`. -/
theorem mem_supportedCoherent_iff [Algebra ℚ k] (Y : Prestack k) (N : Prestack.SupportCondition Y)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (Prestack.supportedCoherent Y N).obj (op ⦋0⦌) ↔
      ∀ y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌,
        IsCoherentWithSupport (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)) (N y)
          (Prestack.sectionValue Y F y.1) :=
  InfinityCat.vertex_mem_fullSubcomplex_iff _

/-- **Over an Artin stack with affine diagonal** a sheaf lies in `Coh_N` exactly when its value at
every affine smooth over the stack is coherent with singular support in `N` there. -/
theorem mem_supportedCoherent_iff_isSmoothOver [Algebra ℚ k] {Y : Prestack k}
    (hY : Prestack.IsArtinStack Y) (N : Prestack.SupportCondition Y)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (Prestack.supportedCoherent Y N).obj (op ⦋0⦌) ↔
      ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (hy : Prestack.IsSmoothOver Y ((Prestack.dgPoints.point Y).app _ y)),
        IsCoherentWithSupport (algebraOf ((Prestack.dgPoints.algebra Y).app _ y))
          (N ⟨y, (SmoothPointsSanity.mem_smoothPoints_iff_isSmoothOver hY y).2 hy⟩)
          (Prestack.sectionValue Y F y) :=
  (mem_supportedCoherent_iff Y N F).trans
    ⟨fun h y hy => h ⟨y, (SmoothPointsSanity.mem_smoothPoints_iff_isSmoothOver hY y).2 hy⟩,
      fun h y => h y.1 ((SmoothPointsSanity.mem_smoothPoints_iff_isSmoothOver hY y.1).1 y.2)⟩

/-- A larger support condition gives a larger category. -/
theorem supportedCoherent_mono [Algebra ℚ k] (Y : Prestack k)
    {N N' : Prestack.SupportCondition Y} (h : ∀ y, N y ⊆ N' y) :
    Prestack.supportedCoherent Y N ≤ Prestack.supportedCoherent Y N' :=
  fun _ _ hx v y => isCoherentWithSupport_mono (h y) (hx v y)

/-- Restriction takes a sheaf to its value at the point. -/
theorem supportedRestriction_module [Algebra ℚ k] (Y : Prestack k)
    (N : Prestack.SupportCondition Y) (y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (F : (Prestack.supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) :
    ((Prestack.supportedRestriction Y N).app _ (y, F)).1.1.2 =
      Prestack.sectionValue Y F.1 y.1 :=
  rfl

/-- On a prestack without points every sheaf lies in `Coh_N`. -/
theorem mem_supportedCoherent_of_isEmpty [Algebra ℚ k] (Y : Prestack k)
    (hY : IsEmpty (Y.points _⦋0⦌)) (N : Prestack.SupportCondition Y)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (Prestack.supportedCoherent Y N).obj (op ⦋0⦌) :=
  (mem_supportedCoherent_iff Y N F).2 fun y => hY.elim y.1.1.1

/-- Example: the ground ring lies in the family supported in the zero section. -/
theorem line_mem_supportedModules_zeroSection [Algebra ℚ k] :
    groundObject (k := k) PUnit.{u + 1} ∈ (Prestack.supportedModules
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (ground k))))
      (Prestack.zeroSectionCondition _)).obj (op ⦋0⦌) := by
  refine (mem_supportedModules_iff _ _ _).2
    ⟨SmoothPointsSanity.dgIdentityPoint_mem_smoothPoints _, ?_⟩
  exact isCoherentWithSupport_mono (Prestack.SupportCondition.subset_ofCharts _)
    ⟨rfl, fun _ => ⟨isCoherent_line k, DG.SingularSupportSanity.singularSupport_free_subset
      (R := groundAlgebra k) fun _ : PUnit.{u + 1} => (0 : ℤ)⟩⟩

/-- The free sheaf on a set of generators of degree zero. -/
noncomputable def freeSheaf [Algebra ℚ k] (Y : Prestack k) (ι : Type u) :
    (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨(InfinityCat.homVertexEquiv _ _
        (Prestack.dgPoints.algebra Y ≫ freeSection (fun _ : ι => (0 : ℤ))),
      InfinityCat.NFin.pt.{u + 1} 1),
    (QCohSanity.vertex_mem_iff Y _ _).2 ⟨rfl, by
      rw [Category.assoc, freeSection_toNFin, SSet.comp_const],
      fun _ => isCoCartesianEdge_freeSection (fun _ : ι => (0 : ℤ)) _⟩⟩,
    (QCohSanity.mem_QCoh_iff Y _).2 rfl⟩

/-- The module of the free sheaf at a dg point is the free module over its algebra. -/
theorem sectionValue_freeSheaf [Algebra ℚ k] (Y : Prestack k) (ι : Type u)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionValue Y (freeSheaf Y ι) y =
      (freeSection (fun _ : ι => (0 : ℤ))).app _ ((Prestack.dgPoints.algebra Y).app _ y) :=
  rfl

/-- Example: the zero sheaf is coherent with every support, on every prestack. -/
theorem zeroSheaf_mem_supportedCoherent [Algebra ℚ k] (Y : Prestack k)
    (N : Prestack.SupportCondition Y) :
    freeSheaf Y PEmpty.{u + 1} ∈ (Prestack.supportedCoherent Y N).obj (op ⦋0⦌) := by
  refine (mem_supportedCoherent_iff Y N _).2 fun y => ?_
  let R := algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)
  let M := SemifreeModule.free R.1.obj (fun _ : PEmpty.{u + 1} => (0 : ℤ))
  have : Subsingleton M.toDGModule.carrier :=
    inferInstanceAs (Subsingleton (PEmpty.{u + 1} →₀ R.1.obj.carrier))
  have : IsEmpty M.basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  refine ⟨rfl, fun _ => ⟨(⟨⟨0, 0, fun n _ x _ => ?_⟩, fun n => ⟨∅, by simp, fun x _ => ?_⟩⟩ :
    M.toDGModule.IsCoherent), ?_⟩⟩
  · exact Subsingleton.elim 0 x ▸ zero_mem _
  · exact Subsingleton.elim 0 x ▸ zero_mem _
  · show DG.singularSupport M ⊆ _
    rw [DG.SingularSupportSanity.singularSupport_eq_empty M]
    exact Set.empty_subset _

/-- The condition on a vertex depends on its tuple alone. -/
theorem isCoherentWithSupport_congr {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} {v w : (moduleFamily k) _⦋0⦌}
    (e : tupleOf v = tupleOf w) (h : IsCoherentWithSupport R N v) :
    IsCoherentWithSupport R N w := by
  have key : ∀ T : SemifreeTuple k, T = tupleOf w →
      ∀ N : Set (PrimeSpectrum (DG.SingularityRing T.alg.1)),
        (∀ a : Fin T.index.card, (T.obj a).toDGModule.IsCoherent ∧
          DG.singularSupport (T.obj a) ⊆ N) → IsCoherentWithSupport T.alg N w := by
    rintro _ rfl N h
    exact ⟨rfl, fun a => ⟨(h a).1, (h a).2⟩⟩
  obtain ⟨h, hv⟩ := h
  subst h
  exact key _ e N fun a => ⟨(hv a).1, (hv a).2⟩

/-- The free section at the ground ring is the free module. -/
theorem tupleOf_freeSection_ground (ι : Type u) :
    tupleOf ((freeSection (fun _ : ι => (0 : ℤ))).app _ (algebraVertex (ground k))) =
      freeTuple k ι :=
  rfl

/-- The structure sheaf of `Spec k` is not coherent with a support that is empty at the identity,
and the sum of countably many copies of it is coherent with no support. -/
theorem not_mem_supportedCoherent [Algebra ℚ k] [Nontrivial k]
    (N : Prestack.SupportCondition
      (Prestack.Spec ((toAnimated k).app _ (algebraVertex (ground k))))) :
    (N ⟨_, SmoothPointsSanity.dgIdentityPoint_mem_smoothPoints (algebraVertex (ground k))⟩ = ∅ →
        freeSheaf _ PUnit.{u + 1} ∉ (Prestack.supportedCoherent _ N).obj (op ⦋0⦌)) ∧
      freeSheaf _ (ULift.{u} ℕ) ∉ (Prestack.supportedCoherent _ N).obj (op ⦋0⦌) := by
  have key : ∀ ι : Type u,
      freeSheaf _ ι ∈ (Prestack.supportedCoherent _ N).obj (op ⦋0⦌) →
      IsCoherentWithSupport (ground k)
        (N ⟨_, SmoothPointsSanity.dgIdentityPoint_mem_smoothPoints (algebraVertex (ground k))⟩)
        (tupleVertex (freeTuple k ι)) := fun ι h => by
    have h' := (mem_supportedCoherent_iff _ N _).1 h
      ⟨_, SmoothPointsSanity.dgIdentityPoint_mem_smoothPoints (algebraVertex (ground k))⟩
    rw [sectionValue_freeSheaf] at h'
    exact h'
  refine ⟨fun hN h => ?_, fun h => ?_⟩
  · have := key _ h
    rw [hN] at this
    exact not_isCoherentWithSupport_line this
  · exact not_isCoherentWithSupport_countable
      (isCoherentWithSupport_mono (Set.subset_univ _) (key _ h))

/-- The affine derived scheme of a semifree dg algebra. -/
noncomputable abbrev affine (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : Prestack k :=
  Prestack.Spec ((toAnimated k).app _ (algebraVertex R))

/-- An affine, as one of the affines smooth over it. -/
noncomputable def identityChart (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (Prestack.smoothPoints (affine R) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨_, Prestack.Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩

/-- So the structure sheaf of `Spec k` is not coherent with a support that misses `Spec k`. -/
theorem structureSheaf_notMem_supportedCoherent [Algebra ℚ k] [Nontrivial k]
    {N : Prestack.SupportCondition (affine (ground k))} (hN : N (identityChart _) = ∅) :
    freeSheaf _ PUnit.{u + 1} ∉ (Prestack.supportedCoherent _ N).obj (op ⦋0⦌) :=
  (not_mem_supportedCoherent N).1 hN

/-- Over `Spec k` not every quasi-coherent sheaf is coherent, whatever support is allowed, since
restriction to the affines remembers the sheaf. -/
theorem exists_not_mem_supportedCoherent [Algebra ℚ k] [Nontrivial k] :
    ∃ F : (Prestack.QCoh (Prestack.Spec ((toAnimated k).app _ (algebraVertex (ground k)))) :
        SSet.{u + 1}) _⦋0⦌,
      F ∉ (Prestack.supportedCoherent
        (Prestack.Spec ((toAnimated k).app _ (algebraVertex (ground k)))) ⊤).obj (op ⦋0⦌) :=
  ⟨_, (not_mem_supportedCoherent ⊤).2⟩

/-- A support condition is known from the subsets that it cuts out on the affines smooth over the
prestack. -/
theorem supportCondition_ext_iff {Y : Prestack k} {N N' : Prestack.SupportCondition Y} :
    N = N' ↔ ∀ y, N y = N' y := by
  refine ⟨fun h _ => h ▸ rfl, fun h => Prestack.SupportCondition.ext (Set.ext fun x => ?_)⟩
  obtain ⟨⟨y, p⟩, rfl⟩ := Quot.exists_rep x
  exact Set.ext_iff.1 (h y) p

/-- Subsets of the singularities of the affines smooth over `Y` come from a support condition, and
then from exactly one, precisely when they correspond along the smooth maps of these affines. -/
theorem existsUnique_supportCondition_iff (Y : Prestack k)
    (S : ∀ y, Set (Prestack.ChartSingularities Y y)) :
    (∃! N : Prestack.SupportCondition Y, ∀ y, N y = S y) ↔
      ∀ (y y' : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y y')
        (φ : (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)).1 ⟶
          (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y')).1),
        (algebraEdge φ).edge = (Prestack.smoothPoints.algebra Y).app _ e.edge →
          ∀ q p, DG.LiesOver φ q p → (q ∈ S y' ↔ p ∈ S y) := by
  refine ⟨fun ⟨N, hN, _⟩ y y' e φ hφ q p h => ?_, fun hS => ?_⟩
  · rw [← hN, ← hN]
    exact N.mem_iff_of_liesOver e hφ h
  · have h := Prestack.SupportCondition.ofCharts_apply hS
    exact ⟨_, h, fun N hN => supportCondition_ext_iff.2 fun y => (hN y).trans (h y).symm⟩

/-- Subsets of the singularities of the affines smooth over `Y` *correspond* along smooth maps. -/
def Correspond {Y : Prestack k} (S : ∀ y, Set (Prestack.ChartSingularities Y y)) : Prop :=
  ∀ (y y' : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y y')
    (φ : (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y)).1 ⟶
      (algebraOf ((Prestack.smoothPoints.algebra Y).app _ y')).1),
    (algebraEdge φ).edge = (Prestack.smoothPoints.algebra Y).app _ e.edge →
      ∀ q p, DG.LiesOver φ q p → (q ∈ S y' ↔ p ∈ S y)

/-- A support condition is the same as subsets that correspond. -/
theorem existsUnique_supportCondition_iff_correspond {Y : Prestack k}
    (S : ∀ y, Set (Prestack.ChartSingularities Y y)) :
    (∃! N : Prestack.SupportCondition Y, ∀ y, N y = S y) ↔ Correspond S :=
  existsUnique_supportCondition_iff Y S

/-- **Over an Artin stack with affine diagonal** a support condition is the same as subsets of the
singularities of all affines smooth over the stack that correspond along the smooth maps between
them. -/
theorem existsUnique_supportCondition_iff_isSmoothOver {Y : Prestack k}
    (hY : Prestack.IsArtinStack Y) (S : ∀ y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      Set (PrimeSpectrum (DG.SingularityRing
        (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1))) :
    (∃! N : Prestack.SupportCondition Y, ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (hy : Prestack.IsSmoothOver Y ((Prestack.dgPoints.point Y).app _ y)),
          N ⟨y, (SmoothPointsSanity.mem_smoothPoints_iff_isSmoothOver hY y).2 hy⟩ = S y) ↔
      ∀ (y y' : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge y y')
        (φ : (algebraOf ((Prestack.dgPoints.algebra Y).app _ y)).1 ⟶
          (algebraOf ((Prestack.dgPoints.algebra Y).app _ y')).1),
        Prestack.IsSmoothOver Y ((Prestack.dgPoints.point Y).app _ y) →
        Prestack.IsSmoothOver Y ((Prestack.dgPoints.point Y).app _ y') →
        animatedAlgebras.IsSmooth ((Prestack.dgPoints.point Y ≫ Y.proj).app _ e.edge) →
        (algebraEdge φ).edge = (Prestack.dgPoints.algebra Y).app _ e.edge →
          ∀ q p, DG.LiesOver φ q p → (q ∈ S y' ↔ p ∈ S y) := by
  have h (y) := SmoothPointsSanity.mem_smoothPoints_iff_isSmoothOver hY y
  have hN (N : Prestack.SupportCondition Y) :
      (∀ y hy, N ⟨y, (h y).2 hy⟩ = S y) ↔ ∀ y, N y = S y.1 :=
    ⟨fun hN y => hN y.1 ((h y.1).1 y.2), fun hN y hy => hN ⟨y, (h y).2 hy⟩⟩
  simp only [hN]
  refine (existsUnique_supportCondition_iff Y fun y => S y.1).trans
    ⟨fun hS y y' e φ hy hy' he => ?_, fun hS y y' e φ => ?_⟩
  · have he' := (SmoothPointsSanity.mem_smoothPoints_edge_iff Y (x := ⟨y, (h y).2 hy⟩)
      (y := ⟨y', (h y').2 hy'⟩) e).2 he
    exact hS ⟨y, (h y).2 hy⟩ ⟨y', (h y').2 hy'⟩
      (SSet.Edge.mk ⟨e.edge, he'⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)) φ
  · exact hS y.1 y'.1 (e.map (Prestack.smoothPoints Y).ι) φ ((h _).1 y.2) ((h _).1 y'.2)
      ((SmoothPointsSanity.mem_smoothPoints_edge_iff Y (e.map (Prestack.smoothPoints Y).ι)).1
        e.edge.2)

/-- Not all subsets do: of two isomorphic affines over one prestack a support condition cannot take
everything on the one and nothing on the other. -/
theorem not_exists_supportCondition_labels {k : Type} [CommRing k] [Nontrivial k] :
    ¬ ∃ N : Prestack.SupportCondition (Prestack.doubledSpec (ground k)),
      ∀ y, N y = {_p | Prestack.doubledLabel (ground k) y = true} := by
  rintro ⟨N, hN⟩
  obtain ⟨e, he⟩ := Prestack.exists_edge_doubledVertex (ground k) true false
  obtain ⟨p, -⟩ := singularSupport_line_nonempty k
  have h : p ∈ N (Prestack.doubledVertex _ false) ↔ p ∈ N (Prestack.doubledVertex _ true) :=
    N.mem_iff_of_liesOver e (φ := 𝟙 (ground k).1) he
      ((DG.SingularityLocusSanity.liesOver_id_iff p p).2 rfl)
  exact Bool.false_ne_true ((hN _).subset (h.2 ((hN _).symm.subset rfl)))

/-- Restriction of the zero sheaf to an affine smooth over the prestack is the zero module there,
lying over that affine. -/
theorem supportedRestriction_zeroSheaf [Algebra ℚ k] (Y : Prestack k)
    (N : Prestack.SupportCondition Y) (y : (Prestack.smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.supportedModulesProj Y N).app _ ((Prestack.supportedRestriction Y N).app _
        (y, ⟨_, zeroSheaf_mem_supportedCoherent Y N⟩)) = y ∧
      (tupleOf ((Prestack.supportedRestriction Y N).app _
        (y, ⟨_, zeroSheaf_mem_supportedCoherent Y N⟩)).1.1.2).alg =
          algebraOf ((Prestack.smoothPoints.algebra Y).app _ y) :=
  ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.supportedRestriction_proj Y N) _) _,
    rfl⟩

/-- Over the prestack with two points no affine is smooth, so the family has no object. -/
theorem not_mem_supportedModules_twoPoints [Algebra ℚ k]
    (N : Prestack.SupportCondition (Prestack.twoPoints k))
    (z : (Prestack.modulesOverPoints (Prestack.twoPoints k) : SSet.{u + 1}) _⦋0⦌) :
    z ∉ (Prestack.supportedModules (Prestack.twoPoints k) N).obj (op ⦋0⦌) := fun h =>
  SmoothPointsSanity.not_mem_smoothPoints_twoPoints _ h.1

section Family

open Prestack

/-- The fibre of the family at an affine smooth over the prestack is the full subcategory of the
modules over its algebra on those that are coherent with support in the condition. -/
theorem exists_iso_fibre [Algebra ℚ k] (Y : Prestack k) (N : SupportCondition Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ θ : (InfinityCat.fullSubcomplex
          (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
          {M | IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
            ((moduleCategoryIncl _).app _ M)} : SSet.{u + 1}) ≅
        (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}),
      θ.hom ≫ (InfinityCat.fibre (supportedModulesProj Y N) y).ι ≫ (supportedModules Y N).ι ≫
          modulesOverPoints.module Y =
        (InfinityCat.fullSubcomplex _ _).ι ≫ moduleCategoryIncl _ :=
  have := isIso_supportedFibreMap Y N y
  ⟨asIso (supportedFibreMap Y N y), rfl⟩

/-- The modules over the algebra of an affine smooth over `Y` that are coherent with support in
`N`. -/
noncomputable abbrev coherentModules [Algebra ℚ k] {Y : Prestack k} (N : SupportCondition Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))).Subcomplex :=
  InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y)

/-- They are the fibre of the family at that affine. -/
theorem exists_coherentModules_iso_fibre [Algebra ℚ k] {Y : Prestack k} (N : SupportCondition Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ θ : (coherentModules N y : SSet.{u + 1}) ≅
        (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1}),
      θ.hom ≫ (InfinityCat.fibre _ y).ι ≫ (supportedModules Y N).ι ≫ modulesOverPoints.module Y =
        (coherentModules N y).ι ≫ moduleCategoryIncl _ :=
  exists_iso_fibre Y N y

/-- So a module over the algebra of an affine is an object of the family over that affine exactly
when it is coherent with support in the condition there. -/
theorem exists_over_iff [Algebra ℚ k] (Y : Prestack k) (N : SupportCondition Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj) :
    (∃ z : (supportedModules Y N : SSet.{u + 1}) _⦋0⦌, (supportedModulesProj Y N).app _ z = y ∧
        (modulesOverPoints.module Y).app _ z.1 = (moduleCategoryIncl _).app _ (moduleObject _ M)) ↔
      M.toDGModule.IsCoherent ∧ DG.singularSupport M ⊆ N y := by
  refine Iff.trans ?_ ((isCoherentWithSupport_moduleObject_iff (N := N y) M).trans
    DG.isCoherent_and_singularSupport_subset_iff.symm)
  constructor
  · rintro ⟨z, rfl, hM⟩
    exact hM ▸ ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 z.2.2).2
  · intro hM
    obtain ⟨θ, hθ⟩ := exists_iso_fibre Y N y
    let m : (InfinityCat.fullSubcomplex
        (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
        {M | IsCoherentWithSupport (algebraOf ((smoothPoints.algebra Y).app _ y)) (N y)
          ((moduleCategoryIncl _).app _ M)} : SSet.{u + 1}) _⦋0⦌ :=
      ⟨moduleObject _ M, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hM⟩
    exact ⟨(θ.hom.app _ m).1, (InfinityCat.vertex_mem_fibre_iff _ _ _).1 (θ.hom.app _ m).2,
      ConcreteCategory.congr_hom (NatTrans.congr_app hθ (op ⦋0⦌)) m⟩

/-- The module `M` is an object over the affine `y` of the family of coherent modules supported
in `N`. -/
def IsObjectOver [Algebra ℚ k] {Y : Prestack k} (N : SupportCondition Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj) : Prop :=
  ∃ z : (supportedModules Y N : SSet.{u + 1}) _⦋0⦌, (supportedModulesProj Y N).app _ z = y ∧
    (modulesOverPoints.module Y).app _ z.1 = (moduleCategoryIncl _).app _ (moduleObject _ M)

open DGExamples in
/-- Example: over `ℚ[ε]` with `|ε| = 1`, the functions on the derived self-intersection of the
origin of a line, the residue field is an object of the family of all coherent modules and, its
singular support being larger than the zero section, not of that for the zero section. -/
theorem residueField_over_identityPoint {o : (smoothPoints (Spec ((toAnimated ℚ).app _
      (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩))) : SSet.{1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint _) :
    (∃ z : (supportedModules _ ⊤ : SSet.{1}) _⦋0⦌,
      (supportedModulesProj _ _).app _ z = o ∧ (modulesOverPoints.module _).app _ z.1 =
        (moduleCategoryIncl ⟨closedOddDual, isSemifree_closedOddDual⟩).app _
          (moduleObject _ OddResidueField.residueField)) ∧
    ¬ ∃ z : (supportedModules _ (.ofCharts fun _ => DG.zeroSectionLocus _) : SSet.{1}) _⦋0⦌,
      (supportedModulesProj _ _).app _ z = o ∧ (modulesOverPoints.module _).app _ z.1 =
        (moduleCategoryIncl ⟨closedOddDual, isSemifree_closedOddDual⟩).app _
          (moduleObject _ OddResidueField.residueField) := by
  obtain ⟨_, ho'⟩ := o
  subst ho
  have hy := finiteType_isQuasiSmooth_smoothPoints_spec
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩) isQuasiSmooth_closedOdd
  exact ⟨(exists_over_iff _ _ ⟨_, ho'⟩ _).2
      ⟨OddResidueField.isCoherent_residueField, Set.subset_univ _⟩,
    fun h => DG.SingularSupportSanity.not_singularSupport_residueField_subset
      (((exists_over_iff _ _ ⟨_, ho'⟩ _).1 h).2.trans_eq
        (zeroSectionCondition_apply _ (fun y => (hy y).1) (fun y => (hy y).2) _))⟩

open DGExamples in
/-- The dg algebra `ℚ[ε]` with `|ε| = 1`. -/
noncomputable abbrev oddNumbers : {R : CommDGAlgCat.{0} ℚ // IsSemifree R} :=
  ⟨closedOddDual, isSemifree_closedOddDual⟩

/-- Over `ℚ[ε]` the residue field is an object for all singularities, not for the zero section. -/
theorem isObjectOver_residueField :
    IsObjectOver ⊤ (identityChart oddNumbers) OddResidueField.residueField ∧
      ¬ IsObjectOver (zeroSectionCondition _) (identityChart oddNumbers)
        OddResidueField.residueField :=
  residueField_over_identityPoint rfl

open DGExamples in
/-- A support condition sees more than the affine schemes: for `ℚ[ε]`, whose degree zero part has
one prime, some condition allows the unit module and not the residue field. -/
theorem exists_separating_supportCondition {o : (smoothPoints (Spec ((toAnimated ℚ).app _
      (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩))) : SSet.{1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint _) :
    ∃ N : SupportCondition (Spec ((toAnimated ℚ).app _
        (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩))),
      (∃ z : (supportedModules _ N : SSet.{1}) _⦋0⦌,
        (supportedModulesProj _ _).app _ z = o ∧ (modulesOverPoints.module _).app _ z.1 =
          (moduleCategoryIncl ⟨closedOddDual, isSemifree_closedOddDual⟩).app _
            (moduleObject _ (SemifreeModule.unit closedOddDual.obj))) ∧
      ¬ ∃ z : (supportedModules _ N : SSet.{1}) _⦋0⦌,
        (supportedModulesProj _ _).app _ z = o ∧ (modulesOverPoints.module _).app _ z.1 =
          (moduleCategoryIncl ⟨closedOddDual, isSemifree_closedOddDual⟩).app _
            (moduleObject _ OddResidueField.residueField) := by
  refine ⟨zeroSectionCondition _, ?_, (residueField_over_identityPoint ho).2⟩
  obtain ⟨_, ho'⟩ := o
  subst ho
  have := OddResidueField.isNoetherianRing_zeroHomology
  have : Finite (SemifreeModule.unit closedOddDual.obj).basis :=
    inferInstanceAs (Finite PUnit)
  have hy := finiteType_isQuasiSmooth_smoothPoints_spec
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩) isQuasiSmooth_closedOdd
  have hs := DG.isCoherent_and_singularSupport_subset_iff.2
    (SemifreeModule.isCoherent_and_mapSupport_subset_of_finite OddResidueField.isCoherent_self
      (SemifreeModule.unit closedOddDual.obj))
  exact (exists_over_iff _ _ ⟨_, ho'⟩ _).2 ⟨hs.1, hs.2.trans
    (zeroSectionCondition_apply _ (fun y => (hy y).1) (fun y => (hy y).2) ⟨_, ho'⟩).ge⟩

/-- Over `ℚ[ε]` some support condition allows the unit module and not the residue field. -/
theorem exists_isObjectOver_unit :
    ∃ N : SupportCondition (affine oddNumbers),
      IsObjectOver N (identityChart _) (SemifreeModule.unit oddNumbers.1.obj) ∧
        ¬ IsObjectOver N (identityChart _) OddResidueField.residueField :=
  exists_separating_supportCondition rfl

/-- **The family lies over the smooth maps**: over the point some map between two of its modules
lies over a map of affines that is not smooth, and is left out. -/
theorem exists_edge_notMem_supportedModules [Nontrivial k] [Algebra ℚ k] :
    ∃ (Y : Prestack k) (N : SupportCondition Y) (z : (modulesOverPoints Y : SSet.{u + 1}) _⦋1⦌),
      (∀ i : Fin 2, (modulesOverPoints Y : SSet.{u + 1}).δ i z ∈
        (supportedModules Y N).obj (op ⦋0⦌)) ∧ z ∉ (supportedModules Y N).obj (op ⦋1⦌) := by
  obtain ⟨e, h₁, h₀, he⟩ := SmoothPointsSanity.exists_edge_notMem_smoothPoints (k := k)
  let N : SupportCondition (point k) := ⟨∅⟩
  let F : (supportedCoherent (point k) N : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, zeroSheaf_mem_supportedCoherent _ N⟩
  let g : (dgPoints (point k) : SSet.{u + 1}) ⟶ (modulesOverPoints (point k) : SSet.{u + 1}) :=
    lift (𝟙 _) (SSet.const F.1) ≫
      Subcomplex.lift (lift (fst _ _) (qcohEvaluation _)) (range_lift_qcohEvaluation_le _)
  refine ⟨point k, N, g.app _ e, fun i => ?_, fun h => he h.1⟩
  have h : (dgPoints (point k) : SSet.{u + 1}).δ i e ∈ (smoothPoints (point k)).obj (op ⦋0⦌) := by
    fin_cases i
    exacts [h₀, h₁]
  rw [← SSet.δ_naturality_apply]
  exact ((supportedRestriction (point k) N).app _ (⟨_, h⟩, F)).2

variable {F : Type u} [Field F] [CharZero F] {Y : Prestack F}

/-- On a quasi-smooth affine the support conditions are the subsets of the spectrum of its
singularity ring. -/
theorem bijective_supportCondition_spec {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hR : Algebra.FiniteType F R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R) :
    Function.Bijective fun N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R))) =>
      N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ :=
  SupportCondition.bijective_apply_spec hR

/-- Example: on a quasi-smooth stack perfect modules are objects of the family for the zero
section. -/
theorem exists_over_of_isPerfect (hY : IsQuasiSmoothStack Y)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : M.toDGModule.IsPerfect) :
    ∃ z : (supportedModules Y (zeroSectionCondition Y) : SSet.{u + 1}) _⦋0⦌,
      (supportedModulesProj Y _).app _ z = y ∧ (modulesOverPoints.module Y).app _ z.1 =
        (moduleCategoryIncl _).app _ (moduleObject _ M) := by
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1 y
  have := Algebra.FiniteType.isNoetherianRing F
    (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
  exact (exists_over_iff Y _ y M).2
    ((DG.isCoherent_and_singularSupport_subset_iff.2
      (SemifreeModule.isCoherent_and_mapSupport_subset_of_isPerfect
        (isCoherent_self_of_isQuasiSmoothAlgebra hft (hY.isQuasiSmoothAlgebra y)) hM)).imp_right
          fun h => h.trans (SupportCondition.subset_ofCharts fun y => DG.zeroSectionLocus _))

/-- For a conical closed subset of the singularities of a quasi-smooth stack the coherent modules
supported in it form a coCartesian fibration over the affines smooth over the stack. -/
theorem isCoCartesianFibration_supportedModulesProj (hY : IsQuasiSmoothStack Y)
    {N : SupportCondition Y} (hN : ∀ y, DG.IsConicClosed (N y)) :
    InfinityCat.IsCoCartesianFibration (supportedModulesProj Y N) :=
  hY.isCoCartesianFibration_supportedModulesProj hN

/-- Over a map `φ` of algebras the coCartesian edges of this fibration are base changes of
modules. -/
theorem exists_baseChange_iso (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    (hN : IsConicalSupportCondition Y N) {e : (supportedModules Y N : SSet.{u + 1}) _⦋1⦌}
    (he : InfinityCat.IsCoCartesianEdge (supportedModulesProj Y N) e)
    {R S : {R : CommDGAlgCat.{u} F // IsSemifree R}} (φ : R.1 ⟶ S.1) (hφ : (algebraEdge φ).edge =
      (smoothPoints.algebra Y).app _ ((supportedModulesProj Y N).app _ e))
    {M : SemifreeModule R.1.obj} (hM : (modulesOverPoints.module Y).app _
      ((supportedModules Y N : SSet.{u + 1}).δ 1 e).1 =
        (moduleCategoryIncl R).app _ (moduleObject R M)) :
    ∃ z : (moduleCategory S) _⦋0⦌, (moduleCategoryIncl S).app _ z =
        (modulesOverPoints.module Y).app _ ((supportedModules Y N : SSet.{u + 1}).δ 0 e).1 ∧
      Nonempty (hoObj (moduleObject S (M.baseChange φ.hom)) ≅ hoObj z) :=
  hY.exists_hoObj_iso_baseChange_of_supportedModulesProj hN he φ hφ hM

/-- The object `z` of the family is the module `M` over the algebra `R`. -/
def IsModule {N : SupportCondition Y} {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (z : (supportedModules Y N : SSet.{u + 1}) _⦋0⦌) (M : (moduleCategory R) _⦋0⦌) : Prop :=
  (modulesOverPoints.module Y).app _ z.1 = (moduleCategoryIncl R).app _ M

/-- A coCartesian edge over `φ` that starts at a module ends at its base change, up to isomorphism
in the homotopy category. -/
theorem exists_isModule_baseChange (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    (hN : IsConicalSupportCondition Y N) {x y : (supportedModules Y N : SSet.{u + 1}) _⦋0⦌}
    {e : SSet.Edge x y} (he : InfinityCat.IsCoCartesianEdge (supportedModulesProj Y N) e.edge)
    {R S : {R : CommDGAlgCat.{u} F // IsSemifree R}} (φ : R.1 ⟶ S.1) (hφ : (algebraEdge φ).edge =
      (smoothPoints.algebra Y).app _ ((supportedModulesProj Y N).app _ e.edge))
    {M : SemifreeModule R.1.obj} (hM : IsModule x (moduleObject R M)) :
    ∃ z : (moduleCategory S) _⦋0⦌, IsModule y z ∧
      Nonempty (hoObj (moduleObject S (M.baseChange φ.hom)) ≅ hoObj z) := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨z, hz, i⟩ := exists_baseChange_iso hY hN he φ hφ hM
  exact ⟨z, hz.symm, i⟩

/-- The coherent sheaves with that support are the coCartesian sections of the fibration, by
restriction, when sheaves descend along smooth maps. -/
theorem exists_isEquivalence_sections (hY : IsQuasiSmoothStack Y)
    (hd : InfinityCat.IsEquivalence (diagramRestriction Y (smoothAffinesSmoothMaps Y).ι))
    {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N) :
    ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
        (InfinityCat.coCartesianSections (supportedModulesProj Y N) (fst _ Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Y N) :=
  hY.exists_isEquivalence_supportedCoherent_sections hN hd

/-- On a quasi-smooth affine this needs no descent, and the sheaves are the objects of the family
over the identity point. -/
theorem exists_isEquivalence_sections_fibre {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hft : Algebra.FiniteType F R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R)
    {N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R)))}
    (hN : IsConicalSupportCondition _ N)
    {o : (smoothPoints (Spec ((toAnimated F).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint (algebraVertex R)) :
    (∃ E : (supportedCoherent _ N : SSet.{u + 1}) ⟶
        (InfinityCat.coCartesianSections (supportedModulesProj _ N) (fst _ Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction _ N)) ∧
    ∃ E : (supportedCoherent _ N : SSet.{u + 1}) ⟶
        (InfinityCat.fibre (supportedModulesProj _ N) o : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.fibre (supportedModulesProj _ N) o).ι =
        lift (SSet.const o) (𝟙 _) ≫ supportedRestriction _ N :=
  ⟨exists_isEquivalence_supportedCoherent_sections_spec ⟨hft, hR⟩ hN,
    exists_isEquivalence_supportedCoherent_fibre_spec ⟨hft, hR⟩ hN ho⟩

/-- Restriction makes the coherent sheaves supported in `N` the coCartesian sections of the
family. -/
def AreSections (N : SupportCondition Y) : Prop :=
  ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (InfinityCat.coCartesianSections (supportedModulesProj Y N) (fst _ Δ[0]) : SSet.{u + 1}),
    InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N)

/-- Restriction to the affine `o` makes the coherent sheaves supported in `N` the objects of the
family over `o`. -/
def AreObjectsOver (N : SupportCondition Y) (o : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ E : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (supportedModulesProj Y N) o : SSet.{u + 1}),
    InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.fibre (supportedModulesProj Y N) o).ι =
      lift (SSet.const o) (𝟙 _) ≫ supportedRestriction Y N

/-- On a quasi-smooth affine both hold for a conical support condition. -/
theorem areSections_and_areObjectsOver {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hft : Algebra.FiniteType F R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R)
    {N : SupportCondition (affine R)} (hN : IsConicalSupportCondition _ N) :
    AreSections N ∧ AreObjectsOver N (identityChart R) :=
  exists_isEquivalence_sections_fibre hft hR hN rfl

/-- Example: on the derived zero locus of finitely many polynomials, a regular sequence or not, the
coherent sheaves supported in the zero section are the coCartesian sections of the family. -/
theorem exists_isEquivalence_sections_koszul {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) F)
    {R : {R : CommDGAlgCat.{u} F // IsSemifree R}} (hR : R.1 = Koszul.algebra f) :
    let Z := Spec ((toAnimated F).app _ (algebraVertex R))
    ∃ E : (supportedCoherent Z (zeroSectionCondition Z) : SSet.{u + 1}) ⟶
        (InfinityCat.coCartesianSections (supportedModulesProj Z (zeroSectionCondition Z))
          (fst _ Δ[0]) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _ =
        MonoidalClosed.curry (supportedRestriction Z (zeroSectionCondition Z)) := by
  obtain ⟨R, h⟩ := R
  obtain rfl : R = Koszul.algebra f := hR
  have hft : Algebra.FiniteType F (Koszul.algebra f).zeroHomology := by
    have h₀ := FurtherNotions.LocallyFiniteType.finiteType_total (Koszul.variableCells F n)
      (fun i hi a ha => eq_zero_of_mem_groundDeg F hi.ne ha)
      (inferInstanceAs (Algebra.FiniteType F F))
    exact FurtherNotions.LocallyFiniteType.finiteType_zeroHomology
      (fun i hi a ha => (Koszul.generators f).eq_zero_of_neg hi ha)
      (FurtherNotions.LocallyFiniteType.finiteType_total (Koszul.equationCells f) (fun i hi a ha =>
        ((Koszul.variableCells F n).generators (groundGenerators F)).eq_zero_of_neg hi ha) h₀)
  have hf := QuasiSmoothSanity.isQuasiSmoothAlgebra_koszul f
  have hy := finiteType_isQuasiSmooth_smoothPoints_spec (R := ⟨_, h⟩) ⟨hft, hf⟩
  exact exists_isEquivalence_supportedCoherent_sections_spec ⟨hft, hf⟩
    (isConicalSupportCondition_zeroSection _ (fun y => (hy y).1) fun y => (hy y).2)

/-- **The limit of the source.**  Let `q` be a fibrewise Ind-completion of the family, so that its
members are the `IndCoh_N(S)`.  For an affine `Z` their limit over the affines `S` smooth over `Z`,
the coCartesian sections of `q`, is the member at `Z` itself, the Ind-completion of `Coh_N(Z)`. -/
theorem exists_isEquivalence_indSections {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    {N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R)))}
    {o : (smoothPoints (Spec ((toAnimated F).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    (ho : o.1 = Spec.dgIdentityPoint (algebraVertex R)) {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints (Spec ((toAnimated F).app _ (algebraVertex R))) : SSet.{u + 1})}
    {i : (supportedModules _ N : SSet.{u + 1}) ⟶ Z}
    (hi : InfinityCat.IsFibrewiseIndCompletion.{u} (supportedModulesProj _ N) q i) :
    (∃ E : (InfinityCat.coCartesianSections q (fst _ Δ[0]) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre q o : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧ E ≫ (InfinityCat.fibre q o).ι = lift (SSet.const o) (𝟙 _) ≫
        MonoidalClosed.uncurry ((InfinityCat.coCartesianSections q (fst _ Δ[0])).ι ≫ fst _ _)) ∧
    ∃ h : i ≫ q = supportedModulesProj _ N,
      InfinityCat.IsIndCompletion.{u} (InfinityCat.fibreMap i h o) := by
  obtain ⟨_, hq, -, ⟨h, hi⟩, -⟩ := hi
  obtain ⟨_, _⟩ := o
  subst ho
  have := quasicategory_smoothPoints (Spec ((toAnimated F).app _ (algebraVertex R)))
  exact ⟨InfinityCat.exists_isEquivalence_fibre_of_isStronglyInitial hq
    (isStronglyInitial_smoothPoints_spec (algebraVertex R)), h, hi _⟩

/-- The value at `o` of the coCartesian sections of `q`. -/
noncomputable abbrev sectionsAt {B Z : SSet.{u + 1}} (q : Z ⟶ B) (o : B _⦋0⦌) :
    (InfinityCat.coCartesianSections q (fst _ Δ[0]) : SSet.{u + 1}) ⟶ Z :=
  lift (SSet.const o) (𝟙 _) ≫
    MonoidalClosed.uncurry ((InfinityCat.coCartesianSections q (fst _ Δ[0])).ι ≫ fst _ _)

/-- In short: on an affine `Z` the limit of the `IndCoh_N(S)` is the Ind-completion of
`Coh_N(Z)`. -/
theorem exists_isEquivalence_sectionsAt {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    {N : SupportCondition (affine R)} {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints (affine R) : SSet.{u + 1})}
    {i : (supportedModules _ N : SSet.{u + 1}) ⟶ Z}
    (hi : InfinityCat.IsFibrewiseIndCompletion.{u} (supportedModulesProj _ N) q i) :
    (∃ E : (InfinityCat.coCartesianSections q (fst _ Δ[0]) : SSet.{u + 1}) ⟶
        (InfinityCat.fibre q (identityChart R) : SSet.{u + 1}),
      InfinityCat.IsEquivalence E ∧
        E ≫ (InfinityCat.fibre q (identityChart R)).ι = sectionsAt q (identityChart R)) ∧
    ∃ h : i ≫ q = supportedModulesProj _ N,
      InfinityCat.IsIndCompletion.{u} (InfinityCat.fibreMap i h (identityChart R)) :=
  exists_isEquivalence_indSections rfl hi

/-- The limit of the members of a family of infinity-categories: its coCartesian sections. -/
noncomputable abbrev familyLimit {B Z : SSet.{u + 1}} (q : Z ⟶ B) :
    ((ihom B).obj Z ⊗ Δ[0] : SSet.{u + 1}).Subcomplex :=
  InfinityCat.coCartesianSections q (fst B Δ[0])

/-- **The limit of the source, with its functor.**  For a quasi-smooth affine `Z` restriction to the
affines `S` smooth over `Z` makes the limit of the `IndCoh_N(S)` the Ind-completion of
`Coh_N(Z)`. -/
theorem exists_isIndCompletion_familyLimit {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hft : Algebra.FiniteType F R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R)
    {N : SupportCondition (affine R)} (hN : IsConicalSupportCondition _ N) {Z : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints (affine R) : SSet.{u + 1})}
    {i : (supportedModules _ N : SSet.{u + 1}) ⟶ Z}
    (hi : InfinityCat.IsFibrewiseIndCompletion.{u} (supportedModulesProj _ N) q i) :
    ∃ Θ : (supportedCoherent _ N : SSet.{u + 1}) ⟶ (familyLimit q : SSet.{u + 1}),
      InfinityCat.IsIndCompletion.{u} Θ ∧
        Θ ≫ (familyLimit q).ι ≫ fst _ _ = MonoidalClosed.curry (supportedRestriction _ N ≫ i) :=
  exists_isIndCompletion_sections_spec ⟨hft, hR⟩ hN hi

/-- Example: on a quasi-smooth stack perfect sheaves are coherent with support in the zero
section. -/
theorem mem_supportedCoherent_of_isPerfect (hY : IsQuasiSmoothStack Y)
    {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hG : IsPerfectObject Y G) :
    G ∈ (supportedCoherent Y (zeroSectionCondition Y)).obj (op ⦋0⦌) := by
  refine mem_supportedCoherent_of_isPerfectObject (fun y => ?_)
    (fun _ => SupportCondition.subset_ofCharts fun y => DG.zeroSectionLocus _) hG
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1 y
  exact ⟨Algebra.FiniteType.isNoetherianRing F _,
    isCoherent_self_of_isQuasiSmoothAlgebra hft (hY.isQuasiSmoothAlgebra y)⟩

/-- On a quasi-smooth stack the tensor product of a sheaf in `Coh_N` with a perfect one lies in
`Coh_N`. -/
theorem mem_supportedCoherent_of_isTensorTriple (hY : IsQuasiSmoothStack Y)
    {N : SupportCondition Y} {A P T : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (hA : A ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) (hP : IsPerfectObject Y P)
    {p : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌} {a : SSet.Edge p A.1} {b : SSet.Edge p P.1}
    {t : SSet.Edge p T.1}
    (h : haveI := quasicategory_dgAlgebra F
      (sheafTensorCategory (isCoCartesianFamily_moduleFamilyProj F) Y).IsTensorTriple a b t) :
    T ∈ (supportedCoherent Y N).obj (op ⦋0⦌) :=
  have := quasicategory_dgAlgebra F
  Prestack.mem_supportedCoherent_of_isTensorTriple _ (fun y =>
    have := finiteType_zeroHomology_smoothPoints hY.2.1 y
    Algebra.FiniteType.isNoetherianRing F _) hA hP h

/-- A retract of a sheaf in `Coh_N` lies in `Coh_N`. -/
theorem mem_supportedCoherent_of_retract {N : SupportCondition Y}
    {A B : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (r : Retract (hoObj A) (hoObj B))
    (hB : B ∈ (supportedCoherent Y N).obj (op ⦋0⦌)) : A ∈ (supportedCoherent Y N).obj (op ⦋0⦌) :=
  Prestack.mem_supportedCoherent_of_retract r hB

/-- On a quasi-smooth affine a sheaf lies in `Coh_N` exactly when its module of global sections, its
value at the identity point, is coherent with singular support in `N`. -/
theorem mem_supportedCoherent_spec_iff {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hft : Algebra.FiniteType F R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R)
    {N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R)))}
    (hN : IsConicalSupportCondition _ N)
    {G : (QCoh (Spec ((toAnimated F).app _ (algebraVertex R))) : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule R.1.obj} (i : hoObj ((underlyingEvaluation _
      (Spec.dgIdentityPoint (algebraVertex R))).app _ G) ≅ hoObj (moduleObject R M)) :
    G ∈ (supportedCoherent _ N).obj (op ⦋0⦌) ↔ M.toDGModule.IsCoherent ∧
      DG.singularSupport M ⊆ N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ := by
  let Y := Spec ((toAnimated F).app _ (algebraVertex R))
  let o : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ :=
    ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩
  let ev := underlyingEvaluation Y o.1
  refine Iff.trans ?_ ((isCoherentWithSupport_moduleObject_iff (N := N o) M).trans
    DG.isCoherent_and_singularSupport_subset_iff.symm)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (mem_supportedCoherent_iff _ N G).1 h o
    rw [sectionValue_eq_underlyingEvaluation] at h'
    exact IsCoherentWithSupport.of_iso (R := R) i.symm h'
  obtain ⟨E, hE, hE'⟩ := (exists_isEquivalence_sections_fibre hft hR hN (o := o) rfl).2
  obtain ⟨θ, hθ⟩ := exists_iso_fibre Y N o
  let J := (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N o)).ι
  let m : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N o) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨moduleObject R M, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 h⟩
  have := InfinityCat.isEquivalence_hoFunctor_map hE
  have := InfinityCat.isEquivalence_hoFunctor_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint (algebraVertex R)).2.2
  let G' : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌ :=
    ((hoFunctor.map E).toFunctor.objPreimage (hoObj (θ.hom.app _ m))).as.as
  have hG : (θ.inv ≫ J).app _ (E.app _ G') = ev.app _ G'.1 := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((Iso.inv_comp_eq θ).2 hθ.symm) (op ⦋0⦌)) (E.app _ G')
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hE' (op ⦋0⦌)) G'
    exact Subtype.ext (Subtype.ext (h₁.trans ((congrArg (fun z =>
      (modulesOverPoints.module Y).app _ (Subtype.val z)) h₂).trans
        ((congrArg (fun z => sectionValue Y G'.1 (Subtype.val z))
          (InfinityCat.const_app_vertex o G')).trans (sectionValue_eq_underlyingEvaluation _ _)))))
  have hm : (θ.inv ≫ J).app _ (θ.hom.app _ m) = moduleObject R M :=
    congrArg (J.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app θ.hom_inv_id _) m)
  have e : hoObj (ev.app _ G) ≅ hoObj (ev.app _ G'.1) := i ≪≫ (hG ▸ hm ▸
    ((hoFunctor.map (θ.inv ≫ J)).toFunctor.mapIso
      ((hoFunctor.map E).toFunctor.objObjPreimageIso (hoObj (θ.hom.app _ m)))).symm)
  exact mem_supportedCoherent_of_iso ((hoFunctor.map ev).toFunctor.preimageIso e) G'.2

/-- The module `M` is the value of the sheaf `G` at the affine of `R` itself. -/
def IsGlobalSections {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (G : (QCoh (affine R) : SSet.{u + 1}) _⦋0⦌) (M : SemifreeModule R.1.obj) : Prop :=
  Nonempty (hoObj ((underlyingEvaluation _ (identityChart R).1).app _ G) ≅ hoObj (moduleObject R M))

/-- So on a quasi-smooth affine `Coh_N` is known from global sections. -/
theorem mem_supportedCoherent_iff_of_isGlobalSections
    {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hft : Algebra.FiniteType F R.1.zeroHomology) (hR : DG.IsQuasiSmoothAlgebra R)
    {N : SupportCondition (affine R)} (hN : IsConicalSupportCondition _ N)
    {G : (QCoh (affine R) : SSet.{u + 1}) _⦋0⦌} {M : SemifreeModule R.1.obj}
    (h : IsGlobalSections G M) :
    G ∈ (supportedCoherent _ N).obj (op ⦋0⦌) ↔
      M.toDGModule.IsCoherent ∧ DG.singularSupport M ⊆ N (identityChart R) :=
  let ⟨i⟩ := h
  mem_supportedCoherent_spec_iff hft hR hN i

omit [CharZero F] in
/-- The whole of the singularities is a conical support condition. -/
theorem isConicalSupportCondition_top (Y : Prestack F) : IsConicalSupportCondition Y ⊤ := fun y =>
  (congrArg DG.IsConicClosed PrimeSpectrum.zeroLocus_empty).mp
    (DG.isConicClosed_zeroLocus (R := (algebraOf ((smoothPoints.algebra Y).app _ y)).1)
      fun _ h => h.elim)

open DGExamples in
/-- Example: on the derived self-intersection of the origin of a line the residue field is a
coherent sheaf, and is not supported in the zero section. -/
theorem exists_mem_supportedCoherent_notMem_zeroSection :
    let Z := Spec ((toAnimated ℚ).app _
      (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩))
    ∃ G : (QCoh Z : SSet.{1}) _⦋0⦌, G ∈ (supportedCoherent Z ⊤).obj (op ⦋0⦌) ∧
      G ∉ (supportedCoherent Z (zeroSectionCondition Z)).obj (op ⦋0⦌) := by
  have := InfinityCat.isEquivalence_hoFunctor_map
    (SatakeTheory.AnimatedEquivalence.isEquivalence_evaluation_dgIdentityPoint
      (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩)).2.2
  let K := (hoFunctor.map (underlyingEvaluation _ (Spec.dgIdentityPoint
    (algebraVertex ⟨closedOddDual, isSemifree_closedOddDual⟩)))).toFunctor
  obtain ⟨hft, hR⟩ := isQuasiSmooth_closedOdd
  have hy := finiteType_isQuasiSmooth_smoothPoints_spec
    (R := ⟨closedOddDual, isSemifree_closedOddDual⟩) isQuasiSmooth_closedOdd
  have i := K.objObjPreimageIso (hoObj (moduleObject ⟨closedOddDual, isSemifree_closedOddDual⟩
    OddResidueField.residueField))
  refine ⟨(K.objPreimage _).as.as, (mem_supportedCoherent_spec_iff hft hR
    (isConicalSupportCondition_top _) i).2 ⟨OddResidueField.isCoherent_residueField,
      Set.subset_univ _⟩, fun h => ?_⟩
  refine DG.SingularSupportSanity.not_singularSupport_residueField_subset
    (((mem_supportedCoherent_spec_iff hft hR (isConicalSupportCondition_zeroSection _
      (fun y => (hy y).1) fun y => (hy y).2) i).1 h).2.trans_eq
        (zeroSectionCondition_apply _ (fun y => (hy y).1) (fun y => (hy y).2) _))

/-- On a quasi-smooth stack the structure sheaf is coherent with support in the zero section. -/
theorem structureSheaf_mem_supportedCoherent (hY : IsQuasiSmoothStack Y) :
    freeSheaf Y PUnit.{u + 1} ∈ (supportedCoherent Y (zeroSectionCondition Y)).obj (op ⦋0⦌) := by
  refine (mem_supportedCoherent_iff Y _ _).2 fun y => ?_
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1 y
  exact isCoherentWithSupport_mono (SupportCondition.subset_ofCharts _)
    ⟨rfl, fun _ => ⟨SemifreeModule.isCoherent_free_punit
      (isCoherent_self_of_isQuasiSmoothAlgebra hft (hY.isQuasiSmoothAlgebra y)) 0,
      DG.SingularSupportSanity.singularSupport_free_subset fun _ : PUnit.{u + 1} => (0 : ℤ)⟩⟩

/-- Example: the torsors under a finite group form a stack that is no scheme.  Its structure sheaf
is coherent with support in the zero section, and a free sheaf of infinite rank is coherent with no
support. -/
theorem structureSheaf_finiteGroupTorsors (F : Type u) [Field F] [CharZero F] (Γ : Type)
    [Fintype Γ] [DecidableEq Γ] [Group Γ] [Nontrivial Γ] :
    ¬ IsQuasiCompactScheme (finiteGroupTorsors F Γ) ∧
      freeSheaf (finiteGroupTorsors F Γ) PUnit.{u + 1} ∈
        (supportedCoherent _ (zeroSectionCondition _)).obj (op ⦋0⦌) ∧
      ∀ N, freeSheaf (finiteGroupTorsors F Γ) (ULift.{u} ℕ) ∉
        (supportedCoherent _ N).obj (op ⦋0⦌) := by
  obtain ⟨hY, hs⟩ := QuasiSmoothStackSanity.isQuasiSmoothStack_finiteGroupTorsors F Γ
  refine ⟨hs, structureSheaf_mem_supportedCoherent hY, fun N h => ?_⟩
  -- a trivial torsor over the ground algebra is a smooth point
  have h₀ : InfinityCat.IsStronglyInitial ((finiteGroupTorsors F Γ).proj.app _
      (torsorPrestack.trivialPoint F _)) := torsorPrestack.isStronglyInitial_trivialPoint F _
  obtain ⟨e⟩ := h₀.nonempty_edge ((toAnimated F).app _ (algebraVertex (ground F)))
  obtain ⟨x, -, hx, -⟩ := leftFibrations.exists_edge_lift (finiteGroupTorsors F Γ).property _ e
  let v : (smoothPoints (finiteGroupTorsors F Γ) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨(x, algebraVertex (ground F)), hx⟩, (SmoothPointsSanity.mem_smoothPoints_vertex_iff _ _).2
      (torsorPrestack.isSmoothPoint (hx.symm ▸ isStronglyInitial_toAnimated_ground F))⟩
  have h' := (mem_supportedCoherent_iff _ N _).1 h v
  rw [sectionValue_freeSheaf] at h'
  exact not_isCoherentWithSupport_countable (isCoherentWithSupport_mono (Set.subset_univ _)
    (isCoherentWithSupport_congr (tupleOf_freeSection_ground _) h'))

end Family

end DerivedGeometry.SupportedCoherentSanity
