import Canon.Lemmas.DerivedGeometry.DG.GradedMultilinearComp
import Canon.Lemmas.DerivedGeometry.DG.SemifreeInduction
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.ScalarSpan

/-!
# Multilinear maps lift uniquely to contracted resolutions

A contracted resolution of a dg module is a semifree one with a section of the resolution map and
a contracting homotopy of its kernel, both with values in the combinations of generators with
scalar coefficients, the homotopy vanishing on these.  A semilinear multilinear map has exactly
one lift whose values on tuples of generators have scalar coefficients.  So such resolutions are
functorial for multilinear maps, composition included.

## Main definitions and results

* `DerivedGeometry.ContractedResolution M`;
* `DerivedGeometry.ContractedResolution.IsLift`: the lifts, with `exists_isLift`,
  `IsLift.eq`, `IsLift.comp` and `isLift_proj`;
* `DerivedGeometry.ContractedResolution.exists_cycle_preimage`,
  `DerivedGeometry.ContractedResolution.exists_primitive`: the resolution map is bijective on
  homology.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul DerivedGeometry.SemifreeModule

namespace DerivedGeometry

variable {k : Type v} [CommRing k]

/-- A semifree resolution with a section and a contracting homotopy that take values in the
combinations of generators with scalar coefficients. -/
structure ContractedResolution {A : DGAlgCat.{u} k} (M : DGModule A) where
  /-- The semifree module. -/
  Q : SemifreeModule A
  /-- The resolution map. -/
  map : Q.toDGModule ⟶ M
  /-- The section. -/
  sec : M.carrier →+ Q.toDGModule.carrier
  sec_mem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → sec x ∈ Q.toDGModule.deg n
  d_sec : ∀ x, Q.toDGModule.d (sec x) = sec (M.d x)
  sec_mem_scalarSpan : ∀ x, sec x ∈ Q.scalarSpan
  map_sec : ∀ x, map.toLinearMap (sec x) = x
  /-- The homotopy. -/
  homotopy : Q.toDGModule.carrier →+ Q.toDGModule.carrier
  homotopy_mem : ∀ {n : ℤ} {x : Q.toDGModule.carrier}, x ∈ Q.toDGModule.deg n →
    homotopy x ∈ Q.toDGModule.deg (n + 1)
  homotopy_mem_scalarSpan : ∀ x, homotopy x ∈ Q.scalarSpan
  homotopy_eq_zero : ∀ {x}, x ∈ Q.scalarSpan → homotopy x = 0
  map_homotopy : ∀ x, map.toLinearMap (homotopy x) = 0
  d_homotopy : ∀ x, Q.toDGModule.d (homotopy x) + homotopy (Q.toDGModule.d x) =
    x - sec (map.toLinearMap x)

namespace ContractedResolution

section Homology

variable {A : DGAlgCat.{u} k} {M : DGModule A} (R : ContractedResolution M) {n : ℤ}

/-- Every cycle is the image of a cycle. -/
theorem exists_cycle_preimage {y : M.carrier} (hy : y ∈ M.deg n) (hdy : M.d y = 0) :
    ∃ x ∈ R.Q.toDGModule.deg n, R.Q.toDGModule.d x = 0 ∧ R.map.toLinearMap x = y :=
  ⟨R.sec y, R.sec_mem hy, by rw [R.d_sec, hdy, map_zero], R.map_sec y⟩

/-- A cycle whose image is a boundary is a boundary. -/
theorem exists_primitive {x : R.Q.toDGModule.carrier} (hx : x ∈ R.Q.toDGModule.deg n)
    (hdx : R.Q.toDGModule.d x = 0) {w : M.carrier} (hw : w ∈ M.deg (n + 1))
    (hdw : M.d w = R.map.toLinearMap x) :
    ∃ z ∈ R.Q.toDGModule.deg (n + 1), R.Q.toDGModule.d z = x := by
  refine ⟨R.homotopy x + R.sec w, add_mem (R.homotopy_mem hx) (R.sec_mem hw), ?_⟩
  have h := R.d_homotopy x
  rw [hdx, map_zero, add_zero] at h
  rw [map_add, h, R.d_sec, hdw, sub_add_cancel]

end Homology

variable {A B C : CommDGAlgCat.{u} k} {p q : ℕ} {M : Fin p → DGModule A.obj}
  {N : DGModule B.obj} {φ : A.obj ⟶ B.obj} {S : Finset (Fin p)}
  (R : ∀ a, ContractedResolution (M a)) (R' : ContractedResolution N)

/-- A tuple of elements of resolutions, mapped to the modules. -/
noncomputable def image (x : ∀ a, (R a).Q.toDGModule.Homog) : ∀ a, (M a).Homog :=
  mapTuple (fun a => (R a).map.toLinearMap.toAddMonoidHom)
    (fun a _ _ hu => (R a).map.map_mem hu) x

/-- The image of a tuple with the differential applied to one member. -/
theorem image_slot_boundary (x : ∀ a, (R a).Q.toDGModule.Homog) (a : Fin p) :
    image R (DGModule.slot x a (x a).boundary) =
      DGModule.slot (image R x) a (image R x a).boundary := by
  refine (mapTuple_slot _ _ x a _).trans (congrArg _ (DGModule.Homog.ext rfl ?_))
  exact (R a).map.map_d (x a).val

/-- A multilinear map preceded by the resolution maps. -/
theorem isGradedMultilinear_image (f : MultilinearMap φ M S N) :
    IsGradedMultilinear φ (fun a => (R a).Q.toDGModule) S N 0 0
      fun x => f.toFun (image R x) := by
  have h := f.isGradedMultilinear.precomp (χ := 𝟙 A.obj)
    (fun a => (R a).map.toLinearMap.toAddMonoidHom) (fun a _ _ hu => (R a).map.map_mem hu)
    fun a r u => (R a).map.toLinearMap.map_smul r u
  rw [Category.id_comp] at h
  exact h

/-- A multilinear map followed by the resolution map. -/
theorem isGradedMultilinear_map
    {g : (∀ a, (R a).Q.toDGModule.Homog) → R'.Q.toDGModule.carrier}
    (hg : IsGradedMultilinear φ (fun a => (R a).Q.toDGModule) S R'.Q.toDGModule 0 0 g) :
    IsGradedMultilinear φ (fun a => (R a).Q.toDGModule) S N 0 0
      fun x => R'.map.toLinearMap (g x) := by
  have h := hg.postcomp (χ := 𝟙 B.obj) R'.map.toLinearMap.toAddMonoidHom R'.map.map_mem
    fun r v => R'.map.toLinearMap.map_smul r v
  rw [Category.comp_id] at h
  exact h

/-- A *lift* of a multilinear map to contracted resolutions: it lies over the map and its values
on tuples of generators have scalar coefficients. -/
structure IsLift (f : MultilinearMap φ M S N)
    (g : MultilinearMap φ (fun a => (R a).Q.toDGModule) S R'.Q.toDGModule) : Prop where
  map_apply : ∀ x, R'.map.toLinearMap (g.toFun x) = f.toFun (image R x)
  gen_mem : ∀ i : Gens (fun a => (R a).Q) S, g.toFun (genTuple i) ∈ R'.Q.scalarSpan

variable {R R'}

/-- A multilinear map has a lift. -/
theorem exists_isLift (f : MultilinearMap φ M S N) :
    ∃ g, IsLift R R' f g := by
  classical
  let fε : (∀ a, (R a).Q.toDGModule.Homog) → N.carrier := fun x => f.toFun (image R x)
  have hfε := isGradedMultilinear_image R f
  have hd : ∀ i : Gens (fun a => (R a).Q) S,
      N.d (fε (genTuple i)) = prescribedBoundary fε i := fun i => by
    refine (f.d_apply' _).trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [← image_slot_boundary]
    rfl
  obtain ⟨g, hg⟩ := exists_multilinearMap_of_step (M := fun a => (R a).Q) φ S R'.Q.toDGModule
    (fun i v => v ∈ R'.Q.scalarSpan ∧ R'.map.toLinearMap v = fε (genTuple i))
    fun f' hf' i hlow hcyc => by
      let D := prescribedBoundary f' i
      have hεD : R'.map.toLinearMap D = N.d (fε (genTuple i)) := by
        rw [hd, ← (isGradedMultilinear_map R R' hf').prescribedBoundary_congr hfε i
          fun j hj => (hlow j hj).2]
        simp only [D, prescribedBoundary, map_sum, map_zsmul]
      refine ⟨R'.homotopy D + R'.sec (fε (genTuple i)), add_mem ?_ ?_,
        ⟨add_mem (R'.homotopy_mem_scalarSpan _) (R'.sec_mem_scalarSpan _), ?_⟩, ?_⟩
      · simpa [D] using R'.homotopy_mem (hf'.prescribedBoundary_mem i)
      · refine R'.sec_mem ?_
        have h := hfε.mem (genTuple i)
        rwa [add_zero, sum_degree_genTuple] at h
      · rw [map_add, R'.map_homotopy, R'.map_sec, zero_add]
      · have h := R'.d_homotopy D
        rw [show R'.Q.toDGModule.d D = 0 from hcyc, map_zero, add_zero] at h
        rw [map_add, h, R'.d_sec, hεD, sub_add_cancel]
  refine ⟨g, fun x => sub_eq_zero.1 ?_, fun i => (hg i).1⟩
  exact ((isGradedMultilinear_map R R' g.isGradedMultilinear).sub hfε).eq_zero
    (fun i => sub_eq_zero.2 (hg i).2) x

/-- Two lifts of a multilinear map are equal. -/
theorem IsLift.eq {f : MultilinearMap φ M S N}
    {g g' : MultilinearMap φ (fun a => (R a).Q.toDGModule) S R'.Q.toDGModule}
    (hg : IsLift R R' f g) (hg' : IsLift R R' f g') : g = g' := by
  refine multilinearMap_ext_gen fun i => sub_eq_zero.1 ?_
  have hδ := g.isGradedMultilinear.sub g'.isGradedMultilinear
  induction hi : Gens.rank i using Nat.strong_induction_on generalizing i with
  | h r ih =>
    subst hi
    have hG : g.toFun (genTuple i) - g'.toFun (genTuple i) ∈ R'.Q.scalarSpan :=
      sub_mem (hg.gen_mem i) (hg'.gen_mem i)
    have hd : R'.Q.toDGModule.d (g.toFun (genTuple i) - g'.toFun (genTuple i)) = 0 := by
      rw [map_sub, g.d_apply', g'.d_apply', ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [← smul_sub, hδ.slot_boundary_eq_zero i (fun j hj => ih _ hj j rfl) ha, smul_zero]
    have h := R'.d_homotopy (g.toFun (genTuple i) - g'.toFun (genTuple i))
    rw [R'.homotopy_eq_zero hG, map_zero, hd, map_zero, zero_add, map_sub R'.map.toLinearMap,
      hg.map_apply, hg'.map_apply, sub_self, map_zero, sub_zero] at h
    exact h.symm

/-- Lifts compose. -/
theorem IsLift.comp {L : Fin q → DGModule B.obj} {K : DGModule C.obj} {ψ : B.obj ⟶ C.obj}
    {α : Fin p → Option (Fin q)} {T : Finset (Fin q)}
    {RL : ∀ j, ContractedResolution (L j)} {RK : ContractedResolution K}
    {f : ∀ j, MultilinearMap φ M (fibre α j) (L j)}
    {f' : ∀ j, MultilinearMap φ (fun a => (R a).Q.toDGModule) (fibre α j) (RL j).Q.toDGModule}
    {g : MultilinearMap ψ L T K}
    {g' : MultilinearMap ψ (fun j => (RL j).Q.toDGModule) T RK.Q.toDGModule}
    (hf : ∀ j, IsLift R (RL j) (f j) (f' j)) (hg : IsLift RL RK g g')
    (hS : IsPreimage α T S) :
    IsLift R RK (MultilinearMap.comp f g hS) (MultilinearMap.comp f' g' hS) where
  map_apply x := by
    simp only [MultilinearMap.comp_toFun, map_zsmul, hg.map_apply]
    refine congrArg₂ (fun (s : ℤ) (v : K.carrier) => s • v) rfl (g.congr' fun j _ => ?_)
    exact DGModule.Homog.ext rfl ((hf j).map_apply x)
  gen_mem i := by
    rw [MultilinearMap.comp_toFun]
    refine zsmul_mem (g'.mem_of_mem_scalarSpan (M := fun j => (RL j).Q) RK.Q.scalarSpan
      (fun c _ hv => RK.Q.algebraMap_smul_mem_scalarSpan c hv) hg.gen_mem _ fun j hj => ?_) _
    let i' : Gens (fun a => (R a).Q) (fibre α j) := fun a =>
      i ⟨a.1, hS.mem hj (mem_fibre.1 a.2)⟩
    change (f' j).toFun (genTuple i) ∈ _
    rw [(f' j).congr' (y := genTuple i') fun a ha => by
      rw [genTuple_of_mem i' ha, genTuple_of_mem i (hS.mem hj (mem_fibre.1 ha))]]
    exact (hf j).gen_mem i'

/-- The identity of a resolution lifts the identity. -/
theorem isLift_proj (a : Fin p) (hS : S = {a}) :
    IsLift R (R a) (MultilinearMap.proj M a S hS)
      (MultilinearMap.proj (fun b => (R b).Q.toDGModule) a S hS) where
  map_apply _ := rfl
  gen_mem i := by
    have ha : a ∈ S := hS ▸ Finset.mem_singleton_self a
    change (genTuple i a).val ∈ _
    rw [genTuple_of_mem i ha]
    exact (R a).Q.gen_mem_scalarSpan _

end ContractedResolution

end DerivedGeometry
