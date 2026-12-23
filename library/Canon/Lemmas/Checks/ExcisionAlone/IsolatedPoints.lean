import Canon.Lemmas.Checks.ExcisionAlone.Excision
import Canon.Lemmas.InfinityCat.CoCartesianSliceEquivalence
import Canon.Lemmas.StratifiedFactorization.DiskUnion
import Canon.Lemmas.Topology.Conical.IsolatedPoints

/-!
# The functor that counts isolated points

A collar has no isolated points, so to have infinitely many of them is a property seen at the ends
of every collar-gluing.

## Main results

* `Checks.ExcisionAlone.ι_comp_theory_eq`: properties that agree on disks give functors with the
  same restriction to disks.
* `Checks.ExcisionAlone.isSeenAtEnds_manyIsolated`: infinitely many isolated points.
-/

open CategoryTheory Opposite Simplicial Topology InfinityCat Set BManifold
open Topology.SnglrFam (HomSimplex)
open FurtherNotions.OneMember

noncomputable section

namespace Checks.ExcisionAlone

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The value at a family. -/
theorem theory_app_vertex {p : SnglrInfty → Prop} (hp : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p X → p Y)
    {x : (mfldTensor B P) _⦋0⦌} {X : SnglrFam} (hx : x.base = SnglrFam.famVertex X) :
    (theory p hp B P).app _ x = nerveEquiv.symm ((weights p hp).obj X) :=
  (congrArg ((weightMap p hp).app (op ⦋0⦌)) hx).trans
    ((ConcreteCategory.congr_hom (congr_app (ofNerve_comp_weightMap p hp) (op ⦋0⦌))
      (ComposableArrows.mk₀ X)).trans (nerveMap_app_mk₀ _ X))

/-- Functors of properties that agree on disks have the same restriction to disks. -/
theorem ι_comp_theory_eq {p p' : SnglrInfty → Prop} (hp : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p X → p Y)
    (hp' : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → p' X → p' Y)
    (h : ∀ X : SnglrInfty, (∃ N : BManifold B, N ∈ IsDisk B ∧ N.space = X.space) → (p X ↔ p' X)) :
    (Disk B P).ι ≫ theory p hp B P = (Disk B P).ι ≫ theory p' hp' B P := by
  refine altSlice.hom_nerve_ext (SumFam.index Weight) (fun x => ?_) rfl
  obtain ⟨X, hX⟩ : ∃ X : SnglrFam, x.1.base = SnglrFam.famVertex X := ⟨_, SnglrFam.eq_ofNerve_mk₀ _⟩
  have hmem := (vertex_mem_fullSubcomplex_iff _).1 x.2
  refine (theory_app_vertex hp hX).trans (Eq.trans ?_ (theory_app_vertex hp' hX).symm)
  exact congrArg (fun w => nerveEquiv.symm (SumFam.mk X.card w)) (funext fun i =>
    congrArg weight (propext (h _ (exists_isDisk_of_mem_diskFamilies hX hmem i))))

/-! ### Isolated points -/

/-- Having infinitely many isolated points. -/
def ManyIsolated (X : SnglrInfty) : Prop := (isolatedPoints X.space.carrier).Infinite

theorem manyIsolated_of_hom {X Y : SnglrInfty} (f : X ⟶ Y) (h : ManyIsolated X) : ManyIsolated Y :=
  (h.image (isOpenEmbedding_space_map f).injective.injOn).mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_isolatedPoints_of_isOpenEmbedding (isOpenEmbedding_space_map f) hx)

theorem exists_manyIsolated_of_isExhaustive {X Y : SnglrFam} (g : X ⟶ Y)
    (hg : SnglrFam.IsExhaustive g) (j : Fin Y.card) (h : ManyIsolated (Y.mem j)) :
    ∃ i, HomSimplex.index g i = some j ∧ ManyIsolated (X.mem i) := by
  by_contra hno
  push Not at hno
  refine h ((Set.finite_iUnion fun i : {i // HomSimplex.index g i = some j} =>
    (Set.not_infinite.1 (hno i.1 i.2)).image (space.map (HomSimplex.map g i.1 j i.2))).subset
      fun y hy => ?_)
  obtain ⟨i, hi, x, hx⟩ := (SnglrFam.exists_sendsPoint_iff g ⟨j, y⟩).1 (hg ⟨j, y⟩)
  have hx' : space.map (HomSimplex.map g i j hi) x = y := hx
  exact mem_iUnion.2 ⟨⟨i, hi⟩, x, mem_isolatedPoints_of_map
    (isOpenEmbedding_space_map (HomSimplex.map g i j hi)) (hx' ▸ hy), hx'⟩

/-- A product with an open interval has no isolated point. -/
theorem notMem_isolatedPoints_of_homeomorph {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    {g : X → ℝ} (e : g ⁻¹' Ioo (-1) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F) {x : X}
    (hx : g x ∈ Ioo (-1) 1) : x ∉ isolatedPoints X := fun h => by
  let w : g ⁻¹' Ioo (-1) 1 := ⟨x, hx⟩
  have h₁ : IsOpen {w} := by
    have := IsOpen.preimage continuous_subtype_val h (f := (Subtype.val : g ⁻¹' Ioo (-1) 1 → X))
    rwa [show (Subtype.val : g ⁻¹' Ioo (-1) 1 → X) ⁻¹' {x} = {w} from
      Set.ext fun z => by simp [w, Subtype.ext_iff]] at this
  have h₂ : IsOpen {e w} := by simpa using e.isOpenMap _ h₁
  have h₃ : IsOpen {(e w).1} := by
    have := h₂.preimage (Continuous.prodMk_left (e w).2)
    rwa [show (fun t => (t, (e w).2)) ⁻¹' {e w} = {(e w).1} from
      Set.ext fun t => by simp [Prod.ext_iff]] at this
  have h₄ : IsOpen {((e w).1 : ℝ)} := by
    simpa using (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenMap_subtype_val _ h₃
  exact not_isOpen_singleton _ h₄

/-- To have infinitely many isolated points is seen at the ends. -/
theorem isSeenAtEnds_manyIsolated : IsSeenAtEnds ManyIsolated := by
  intro X Y Z F _ g e he a b h hZ
  refine (hZ.mono fun z hz => ?_).of_image (space.map a)
  have hgz : g (b.1 (0, z)) ∉ Ioo (-1) 1 := fun hgz =>
    notMem_isolatedPoints_of_homeomorph e hgz
      (mem_isolatedPoints_of_isOpenEmbedding (isOpenEmbedding_space_map b) hz)
  obtain ⟨y, rfl⟩ := h z hgz
  exact ⟨y, mem_isolatedPoints_of_map (isOpenEmbedding_space_map a) hz, rfl⟩

end Checks.ExcisionAlone
