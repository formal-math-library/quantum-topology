/-
Bordisms of dimension 0|1 from finite coverings.
-/
import Canon.Lemmas.Supergeometry.OddBordisms
import Canon.Lemmas.Supergeometry.OddLocalFrames
import Canon.Lemmas.Supergeometry.TangentPath

/-!
# Bordisms from finite coverings of the parameters

## Main definitions

* `Checks.coveringBordism hq hq' u`: the bordism `P × ℝ^{0|1}` for a finite covering `P` of the
  parameters.

## Main results

* `Checks.exists_card_fibre_iff`: the number of pieces of a bordism can be any locally constant
  function of the parameters.
* `Checks.injective_proj_of_frame`: a bordism with connected total space and more than one point
  over some parameter is no disjoint union of copies of the odd line.
-/

open TopologicalSpace Set Topology Supermanifold
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {A M N P S T : Supermanifold.{u}}

/-- The bordism `P × ℝ^{0|1}` for a finite covering `P` of the parameters. -/
def coveringBordism {q : Hom P S} (hq : ∀ x, ∃ U : Opens P.space, x ∈ U ∧ q.IsOpenEmbeddingOn U)
    (hq' : IsProperMap q) (u : SheafMap I X (oddLine P)) : EuclideanBordism I X S where
  toOddFamily := coveringLine q hq
  isProperMap := hq'
  toTarget := u

/-- A morphism from `T` to the covering as an isometry from `T × ℝ^{0|1}` to the family. -/
def coveringIsometry {q : Hom P S}
    (hq : ∀ x, ∃ U : Opens P.space, x ∈ U ∧ q.IsOpenEmbeddingOn U) (c : Hom T P) {f : Hom T S}
    (h : q.comp c = f) : OddFamily.Isometry f (.line T) (coveringLine q hq) where
  map := oddLineMap c 1
  proj_comp := (congrArg q.comp (oddLineProj_comp_map c 1)).trans
    (congrArg (Hom.comp · (oddLineProj T)) h)
  isometricAt := by
    rintro _ rfl _ ⟨U, -, rfl⟩ y - hy
    refine OddFamily.isometricAt_line_iff.2 ⟨_, le_rfl,
      (1 : SuperCommAlgebra.OddIsometry (T.functions ⊤)).map (T.restrict le_top), hy, ?_⟩
    refine ((oddLine T).restrict_refl _ _).trans ?_
    exact (congrArg (SuperCommAlgebra.OddIsometry.substitute _)
      (SuperCommAlgebra.adjoinOdd_theta _)).trans (SuperCommAlgebra.OddIsometry.substitute_theta _)

theorem card_fibre_of_frame {Y : OddFamily S} {k : ℕ} (φ : Y.Frame T k) (t : T.space) :
    Nat.card {y // Y.proj y = φ.base t} = k := by
  have h (i) : Y.proj ((φ.map i).map t) = φ.base t :=
    congrArg (fun k : Hom (oddLine T) S => k t) (φ.map i).proj_comp
  refine (Nat.card_eq_of_bijective (fun i => (⟨_, h i⟩ : {y // Y.proj y = φ.base t}))
    ((Function.bijective_iff_existsUnique _).2 fun y => ?_)).symm.trans (Nat.card_fin k)
  exact (existsUnique_congr fun i => Subtype.ext_iff).2 (φ.2 t y.1 y.2)

/-- The number of pieces of a bordism is locally constant. -/
theorem isLocallyConstant_card_fibre (B : EuclideanBordism I X S) :
    IsLocallyConstant fun s => Nat.card {y // B.proj y = s} := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun s => ?_
  obtain ⟨V, k, φ, hs, hφ⟩ := OddFamily.exists_frame B.isProperMap s
  have h (t : V) : Nat.card {y // B.proj y = t.1} = k := by
    have := card_fibre_of_frame φ t
    rwa [hφ] at this
  exact ⟨V, V.2, hs, fun t ht => (h ⟨t, ht⟩).trans (h ⟨s, hs⟩).symm⟩

theorem exists_card_fibre (u : SheafMap I X (oddLine S)) {n : S.space → ℕ}
    (hn : IsLocallyConstant n) :
    ∃ B : EuclideanBordism I X S, ∀ s, Nat.card {y // B.proj y = s} = n s := by
  let O (i : ℕ) : Opens S.space := ⟨n ⁻¹' Ioi i, hn _⟩
  let q : Hom (disjointUnion (fun i => S.sub (O i)) (fun _ => rfl) fun _ => rfl) S :=
    disjointUnionDesc fun i => S.incl (O i)
  have hfib (s : S.space) : Function.Bijective fun i : Fin (n s) =>
      (⟨⟨i, s, i.2⟩, rfl⟩ : {y : Σ i, O i // y.2.1 = s}) := by
    refine ⟨fun i j e => ?_, ?_⟩
    · exact Fin.ext (congrArg (fun y : {y : Σ i, O i // y.2.1 = s} => y.1.1) e)
    · rintro ⟨⟨i, s, hs⟩, rfl⟩
      exact ⟨⟨i, hs⟩, rfl⟩
  have hq' : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨q.toContinuousMap.continuous, fun C hC => ?_, fun s => ?_⟩
  · refine ⟨coveringBordism (q := q) ?_ hq' (u.comp (oddLineMap q 1)), fun s =>
      (Nat.card_eq_of_bijective _ (hfib s)).symm.trans (Nat.card_fin _)⟩
    rintro ⟨i, t⟩
    have h := Hom.IsOpenEmbeddingOn.of_comp (f := q) (isOpenEmbeddingOn_disjointUnionIncl i)
      (isOpenEmbeddingOn_incl (O i))
    exact ⟨_, mem_range_self t, h⟩
  · have e : q '' C = ⋃ i, Subtype.val '' ((fun t : O i => (⟨i, t⟩ : Σ i, O i)) ⁻¹' C) := by
      ext s
      constructor
      · rintro ⟨⟨i, t⟩, h, rfl⟩
        exact mem_iUnion.2 ⟨i, t, h, rfl⟩
      · intro h
        obtain ⟨i, t, h', rfl⟩ := mem_iUnion.1 h
        exact ⟨⟨i, t⟩, h', rfl⟩
    rw [e]
    refine LocallyFinite.isClosed_iUnion (fun s => ⟨n ⁻¹' {n s}, (hn _).mem_nhds rfl,
      (finite_lt_nat (n s)).subset ?_⟩) fun i => ?_
    · rintro i ⟨_, ⟨t, -, rfl⟩, ht⟩
      exact ht ▸ t.2
    · have hi : IsClosed (O i : Set S.space) := by
        rw [← isOpen_compl_iff]
        exact hn (Ioi i)ᶜ
      exact hi.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage continuous_sigmaMk)
  · have : Finite (q ⁻¹' {s}) := .of_surjective _ (hfib s).2
    exact (toFinite (q ⁻¹' {s})).isCompact

/-- **The number of pieces of a bordism depends on the parameters**: the numbers of points of the
total spaces of bordisms over the points of the parameters are the locally constant functions. -/
theorem exists_card_fibre_iff [Nonempty X] {n : S.space → ℕ} :
    (∃ B : EuclideanBordism I X S, ∀ s, Nat.card {y // B.proj y = s} = n s) ↔
      IsLocallyConstant n :=
  ⟨fun ⟨B, h⟩ => funext h ▸ isLocallyConstant_card_fibre B,
    exists_card_fibre (.ofOddPath (.const I S (Classical.arbitrary X)))⟩

/-- The projection of a disjoint union of copies of `S × ℝ^{0|1}` with connected total space is
injective. -/
theorem injective_proj_of_frame {Y : OddFamily S} [PreconnectedSpace Y.total.space] {k : ℕ}
    (φ : Y.Frame S k) (h : φ.base = .id S) : Function.Injective Y.proj := by
  obtain ⟨⟨b, φ⟩, hφ⟩ := φ
  obtain rfl : b = .id S := h
  have hp (i t) : Y.proj ((φ i).map t) = t :=
    congrArg (fun k : Hom (oddLine S) S => k t) (φ i).proj_comp
  have ho (i) : IsOpen (range (φ i).map) := ((φ i).isOpenEmbeddingOn (isOpenEmbeddingOn_id ⊤)
    (Function.LeftInverse.injective (hp i))).isOpenEmbedding.isOpen_range
  have hm {i y} (hy : y ∈ range (φ i).map) : (φ i).map (Y.proj y) = y := by
    obtain ⟨t, rfl⟩ := hy
    exact congrArg (φ i).map (hp i t)
  have hc (i) : IsClosed (range (φ i).map) := by
    refine ⟨(congrArg IsOpen ?_).mpr (isOpen_iUnion fun j : {j // j ≠ i} => ho j)⟩
    ext y
    obtain ⟨j, hj, hu⟩ := hφ (Y.proj y) y rfl
    refine ⟨fun hy => mem_iUnion.2 ⟨⟨j, fun e => hy (e ▸ ⟨_, hj⟩)⟩, _, hj⟩, fun hy hy' => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    exact l.2 ((hu l (hm hl)).trans (hu i (hm hy')).symm)
  intro y y' e
  obtain ⟨j, hj, -⟩ := hφ (Y.proj y) y rfl
  have hy' : y' ∈ range (φ j).map := IsClopen.eq_univ ⟨hc j, ho j⟩ ⟨_, _, hj⟩ ▸ mem_univ y'
  exact hj.symm.trans ((congrArg (φ j).map e).trans (hm hy'))

end Checks

end
