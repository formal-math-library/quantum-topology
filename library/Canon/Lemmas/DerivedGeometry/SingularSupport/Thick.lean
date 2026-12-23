import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.MapSupport

/-!
# Singular support under retracts and extensions

The action of the singularity ring on graded maps commutes with composition, so an element that
kills the identity of a semifree module kills every graded map out of it and into it.  Hence the
singular support of a coherent module is the support of its graded endomorphisms.  The singular
support of a retract lies in that of the module, and the singular support of an extension lies in
the union of those of its two ends.

## Main results

* `DerivedGeometry.DG.mapSupport_eq_support`: the singular support of a coherent module.
* `DerivedGeometry.DG.notMem_mapSupport_iff`: support through the identity alone.
* `DerivedGeometry.DG.mapSupport_subset_of_retract`: retracts.
* `DerivedGeometry.DG.mapSupport_subset_union`: extensions.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F G H : SemifreeModule R.obj}

/-- Composition after the identity changes nothing. -/
theorem homComp_homId_left {n : ℤ} (y : homHomology F.toDGModule G.toDGModule n) :
    homComp (add_zero n) (homId G.toDGModule) y = y := by
  induction y using QuotientAddGroup.induction_on with
  | H y => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))

/-- Composition before the identity changes nothing. -/
theorem homComp_homId_right {n : ℤ} (y : homHomology F.toDGModule G.toDGModule n) :
    homComp (zero_add n) y (homId F.toDGModule) = y := by
  induction y using QuotientAddGroup.induction_on with
  | H y => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))

/-- The component of a composite is read in any index equal to its degree. -/
theorem of_homComp_congr {a b l l' : ℤ} (h : a + b = l) (h' : a + b = l')
    (g : homHomology G.toDGModule H.toDGModule b) (f : homHomology F.toDGModule G.toDGModule a) :
    DirectSum.of (fun m => homHomology F.toDGModule H.toDGModule m) l (homComp h g f) =
      DirectSum.of _ l' (homComp h' g f) := by
  obtain rfl : l = l' := h.symm.trans h'
  rfl

variable [Fact (IsSemifree R)]

/-- Elements of degree zero act on each graded piece through its scalars. -/
theorem algebraMap_smul_of (r : CommDGAlgCat.zeroHomology R) (n : ℤ)
    (y : homHomology F.toDGModule G.toDGModule n) :
    algebraMap _ (SingularityRing R) r •
        DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
      DirectSum.of _ n (r • y) := by
  change singularityAction F G _ _ = _
  rw [AlgHom.commutes, Module.algebraMap_end_apply, ← DirectSum.of_smul]

/-- Composition after a class of any degree is a map of the total modules over the singularity
ring. -/
theorem exists_postcompose {d : ℤ} (f : homHomology G.toDGModule H.toDGModule d) :
    ∃ Ψ : TotalHom F G →+ TotalHom F H,
      (∀ (m l : ℤ) (h : m + d = l) (z : homHomology F.toDGModule G.toDGModule m),
        Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h f z)) ∧
      ∀ (s : SingularityRing R) (x : TotalHom F G), Ψ (s • x) = s • Ψ x := by
  let Ψ : TotalHom F G →+ TotalHom F H :=
    DirectSum.toAddMonoid fun m => (DirectSum.of _ (m + d)).comp (homComp rfl f)
  have hof : ∀ (m l : ℤ) (h : m + d = l) (z : homHomology F.toDGModule G.toDGModule m),
      Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h f z) := fun m l h z =>
    (DirectSum.toAddMonoid_of _ m z).trans (of_homComp_congr rfl h f z)
  refine ⟨Ψ, hof, fun s => ?_⟩
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | of m z =>
      obtain ⟨r, rfl⟩ := toZeroHomology_surjective r
      rw [algebraMap_smul_of, hof m (m + d) rfl, hof m (m + d) rfl, algebraMap_smul_of,
        smul_homHomology, smul_homHomology,
        homComp_assoc (hab := add_zero m) (hbc := zero_add d) (h' := rfl), scalarCycle_comm,
        ← homComp_assoc (hab := rfl) (hbc := add_zero d) (h := add_zero (m + d))]
  | ι ξ =>
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | of m z =>
      rw [ι_smul_of, hof (m - 2) (m + d - 2) (by ring), hof m (m + d) rfl, ι_smul_of]
      exact congrArg (DirectSum.of _ _) (homComp_assoc _ _ _ _ _ _ _)
  | mul a b ha hb => intro x; rw [mul_smul, mul_smul, ha, hb]
  | add a b ha hb => intro x; rw [add_smul, add_smul, map_add, ha, hb]

/-- Composition before a class of any degree is a map of the total modules over the singularity
ring. -/
theorem exists_precompose {d : ℤ} (f : homHomology F.toDGModule G.toDGModule d) :
    ∃ Ψ : TotalHom G H →+ TotalHom F H,
      (∀ (m l : ℤ) (h : d + m = l) (z : homHomology G.toDGModule H.toDGModule m),
        Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h z f)) ∧
      ∀ (s : SingularityRing R) (x : TotalHom G H), Ψ (s • x) = s • Ψ x := by
  let Ψ : TotalHom G H →+ TotalHom F H :=
    DirectSum.toAddMonoid fun m => (DirectSum.of _ (d + m)).comp ((homComp rfl).flip f)
  have hof : ∀ (m l : ℤ) (h : d + m = l) (z : homHomology G.toDGModule H.toDGModule m),
      Ψ (DirectSum.of _ m z) = DirectSum.of _ l (homComp h z f) := fun m l h z =>
    (DirectSum.toAddMonoid_of _ m z).trans (of_homComp_congr rfl h z f)
  refine ⟨Ψ, hof, fun s => ?_⟩
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | of m z =>
      obtain ⟨r, rfl⟩ := toZeroHomology_surjective r
      rw [algebraMap_smul_of, hof m (d + m) rfl, hof m (d + m) rfl, algebraMap_smul_of,
        smul_homHomology, smul_homHomology]
      exact congrArg (DirectSum.of _ _) (homComp_assoc _ _ _ _ _ _ _).symm
  | ι ξ =>
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [smul_add, map_add, ha, hb]
    | of m z =>
      rw [ι_smul_of, hof (m - 2) (d + m - 2) (by ring), hof m (d + m) rfl, ι_smul_of]
      refine congrArg (DirectSum.of _ _) ?_
      rw [← homComp_assoc (hab := show d + -2 = d - 2 by ring)
          (h := show d - 2 + m = d + m - 2 by ring),
        contractAtiyah_natural (show d + -2 = d - 2 by ring) (show -2 + d = d - 2 by ring) ξ f,
        homComp_assoc (hbc := rfl) (h' := show -2 + (d + m) = d + m - 2 by ring)]
  | mul a b ha hb => intro x; rw [mul_smul, mul_smul, ha, hb]
  | add a b ha hb => intro x; rw [add_smul, add_smul, map_add, ha, hb]

/-- Composition before a class of degree zero commutes with the action. -/
theorem precomp_smul (f : homHomology F.toDGModule G.toDGModule 0) (s : SingularityRing R)
    (x : TotalHom G H) : TotalHom.precomp f (s • x) = s • TotalHom.precomp f x := by
  obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := H) f
  rw [show TotalHom.precomp f = Ψ from DirectSum.addHom_ext fun m z =>
    (DirectSum.toAddMonoid_of _ m z).trans (hof m m (zero_add m) z).symm]
  exact hΨ s x

/-- An element of the singularity ring that kills the identity of `F` kills every graded map out
of `F`. -/
theorem smul_eq_zero_of_smul_id_eq_zero {s : SingularityRing R}
    (h : s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0) (x : TotalHom F G) : s • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero s
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  | of n y =>
    obtain ⟨Ψ, hof, hΨ⟩ := exists_postcompose (F := F) y
    rw [← homComp_homId_right y, ← hof 0 n (zero_add n), ← hΨ, h, map_zero]

/-- It kills every graded map into `F`. -/
theorem smul_eq_zero_of_smul_id_eq_zero' {s : SingularityRing R}
    (h : s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0) (x : TotalHom G F) : s • x = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact smul_zero s
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  | of n y =>
    obtain ⟨Ψ, hof, hΨ⟩ := exists_precompose (H := F) y
    rw [← homComp_homId_left y, ← hof 0 n (add_zero n), ← hΨ, h, map_zero]

/-- The points at which the identity of `F` is not killed contain the singular support. -/
theorem mapSupport_subset_zeroLocus : mapSupport F ⊆ PrimeSpectrum.zeroLocus
    {s : SingularityRing R | s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0} := by
  refine closure_minimal (Set.iUnion₂_subset fun P _ _ hp s hs => ?_)
    (PrimeSpectrum.isClosed_zeroLocus _)
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.1 hp
  by_contra h
  exact hx s h (smul_eq_zero_of_smul_id_eq_zero' hs x)

/-- The singular support lies in the support of the graded endomorphisms. -/
theorem mapSupport_subset_support :
    mapSupport F ⊆ Module.support (SingularityRing R) (TotalHom F F) := fun _ hp =>
  Module.mem_support_iff'.2 ⟨DirectSum.of _ 0 (homId F.toDGModule), fun _ hs h =>
    hs (mapSupport_subset_zeroLocus hp h)⟩

/-- **The singular support of a coherent module** is the support of its graded endomorphisms. -/
theorem mapSupport_eq_support (hF : F.toDGModule.IsCoherent) :
    mapSupport F = Module.support (SingularityRing R) (TotalHom F F) :=
  mapSupport_subset_support.antisymm fun _ hp => subset_closure (Set.mem_iUnion₂.2 ⟨F, hF, hp⟩)

/-- The singular support of a coherent module is the support of its graded endomorphisms. -/
theorem singularSupport_eq_support (hF : F.toDGModule.IsCoherent) :
    singularSupport F = Module.support (SingularityRing R) (TotalHom F F) :=
  mapSupport_eq_support hF

/-- The singular support of a coherent module is read on the graded maps to it from all coherent
modules. -/
theorem singularSupport_eq_mapSupport (hF : F.toDGModule.IsCoherent) :
    singularSupport F = mapSupport F :=
  (singularSupport_eq_support hF).trans (mapSupport_eq_support hF).symm

/-- A module is coherent with singular support in `N` if it is coherent and the graded maps to it
from coherent modules are supported in `N`. -/
theorem isCoherent_and_singularSupport_subset_iff {N : Set (PrimeSpectrum (SingularityRing R))} :
    F.toDGModule.IsCoherent ∧ singularSupport F ⊆ N ↔
      F.toDGModule.IsCoherent ∧ mapSupport F ⊆ N :=
  and_congr_right fun hF => by rw [singularSupport_eq_mapSupport hF]

/-- A prime lies outside the singular support of a coherent module iff some element outside it kills
the identity. -/
theorem notMem_mapSupport_iff (hF : F.toDGModule.IsCoherent)
    {p : PrimeSpectrum (SingularityRing R)} :
    p ∉ mapSupport F ↔ ∃ s ∉ p.asIdeal,
      s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = 0 := by
  refine ⟨fun h => ?_, fun ⟨s, hs, hs'⟩ hp => hs (mapSupport_subset_zeroLocus hp hs')⟩
  simp only [mapSupport_eq_support hF, Module.mem_support_iff', not_exists, not_forall,
    not_not] at h
  obtain ⟨s, hs, hs'⟩ := h (DirectSum.of _ 0 (homId F.toDGModule))
  exact ⟨s, hs, hs'⟩

/-- The singular support of a retract, of any degree, lies in that of the module. -/
theorem mapSupport_subset_of_retract {a b : ℤ} (hab : a + b = 0)
    (i : homHomology G.toDGModule F.toDGModule a) (r : homHomology F.toDGModule G.toDGModule b)
    (h : homComp hab r i = homId G.toDGModule) :
    mapSupport G ⊆ mapSupport F := by
  refine closure_mono (Set.iUnion₂_mono fun P _ => ?_)
  obtain ⟨Ψ, hof, hΨ⟩ := exists_postcompose (F := P) i
  obtain ⟨Ψ', hof', -⟩ := exists_postcompose (F := P) r
  refine Module.support_subset_of_injective (⟨Ψ, hΨ⟩ : TotalHom P G →ₗ[SingularityRing R] _)
    (Function.LeftInverse.injective (g := Ψ') fun x => ?_)
  change Ψ' (Ψ x) = x
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of n y =>
    rw [hof n (n + a) rfl, hof' (n + a) n (by omega),
      homComp_assoc (hbc := hab) (h' := add_zero n), h, homComp_homId_left]

/-- The singular support of an extension lies in the union of those of its ends: if every graded map
to `G` that vanishes in `H` comes from `F`, then `G` is supported where `F` or `H` is. -/
theorem mapSupport_subset_union (i : homHomology F.toDGModule G.toDGModule 0)
    (π : homHomology G.toDGModule H.toDGModule 0)
    (hexact : ∀ (P : SemifreeModule R.obj) (n : ℤ) (z : homHomology P.toDGModule G.toDGModule n),
      homComp (add_zero n) π z = 0 → ∃ w, homComp (add_zero n) i w = z) :
    mapSupport G ⊆ mapSupport F ∪ mapSupport H := by
  change closure _ ⊆ closure _ ∪ closure _
  rw [← closure_union]
  refine closure_mono (Set.iUnion₂_subset fun P hP q hq => ?_)
  by_contra hqU
  simp only [Set.mem_union, Set.mem_iUnion₂, not_or, not_exists] at hqU
  obtain ⟨x, hx⟩ := Module.mem_support_iff'.1 hq
  obtain ⟨Ψ, hof, hΨ⟩ := exists_postcompose (F := P) i
  obtain ⟨Θ, hof', hΘ⟩ := exists_postcompose (F := P) π
  have hkill : ∀ K : SemifreeModule R.obj, q ∉ Module.support (SingularityRing R) (TotalHom P K) →
      ∀ y : TotalHom P K, ∃ t ∉ q.asIdeal, t • y = 0 := fun K hK => by
    simpa using mt Module.mem_support_iff'.2 hK
  obtain ⟨t, ht, ht'⟩ := hkill H (hqU.2 P hP) (Θ x)
  have hcomp : ∀ (z : TotalHom P G) (n : ℤ), Θ z n = homComp (add_zero n) π (z n) := fun z n => by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, DirectSum.add_apply, ha, hb]
    | of m z =>
      rw [hof' m m (add_zero m)]
      obtain rfl | hne := eq_or_ne m n
      · rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, DirectSum.of_eq_of_ne _ _ _ hne.symm, map_zero]
  choose w hw using fun n => hexact P n ((t • x) n) (by rw [← hcomp, hΘ, ht', DirectSum.zero_apply])
  classical
  obtain ⟨s, hs, hs'⟩ := hkill F (hqU.1 P hP)
    (∑ n ∈ DFinsupp.support (t • x), DirectSum.of _ n (w n))
  refine hx (s * t) (fun h => (q.isPrime.mem_or_mem h).elim hs ht) ?_
  rw [mul_smul, ← DirectSum.sum_support_of (t • x),
    Finset.sum_congr rfl fun n _ => (congrArg (DirectSum.of _ n) (hw n)).symm.trans
      (hof n n (add_zero n) (w n)).symm, ← map_sum, ← hΨ, hs', map_zero]

end DerivedGeometry.DG
