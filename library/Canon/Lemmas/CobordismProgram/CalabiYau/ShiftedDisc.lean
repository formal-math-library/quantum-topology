import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel

/-!
# A round disc in another plane

Shifting the coordinates of `ℝ^∞` by one takes the model disc to a round disc in the plane of
the second and the third coordinate.

## Main definitions

* `CobordismProgram.shiftedDisc p e`: this disc.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- The shifted pair of coordinate vectors. -/
def shiftedPair (i : Fin 2) : ℕ → ℝ := shiftInf 0 (coordPair i)

/-- The shifted coordinate vectors are orthonormal. -/
theorem isOrthonormalPair_shiftedPair : IsOrthonormalPair shiftedPair := by
  refine ⟨3, fun i r hr => ?_, fun i j => ?_⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm 3 r]
    exact if_neg (by omega)
  · fin_cases i <;> fin_cases j <;>
      simp [shiftedPair, shiftInf, coordPair, Finset.sum_range_succ]

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- A shifted round point is a round point of the shifted plane. -/
theorem shift_roundPoint (s : ExtSimplex 0) (w a : Fin 2 → ℝ) :
    GraphInf.shift 0 (roundPoint E coordPair ![1, 0] p e s w a) =
      roundPoint E shiftedPair ![1, 0] p e s w a := by
  have h : ∀ u : Fin 2 → ℝ, shiftInf 0 (u 0 • coordPair 0 + u 1 • coordPair 1) =
      u 0 • shiftedPair 0 + u 1 • shiftedPair 1 := fun u => funext fun r => by
    cases r <;> simp [shiftedPair, shiftInf]
  simp [GraphInf.shift, roundPoint, h]

/-- The shifted disc as a tuple. -/
def shiftedTuple : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
    (fun i => (cellTop.2.unop i).len) 0 :=
  ⟨(discIntervals, fun β : Fin 1 => GraphInf.shift 0 '' (discTuple p e).1.2 β),
    ⟨3, fun _ => ⟨(StrSimplex.graphSurface discIntervals tiltTimes
      isDiscIntervals_discIntervals.isCutGraph p e).shift 0,
      rfl, StrSimplex.graphInf_shift _ _⟩⟩, Subsingleton.pairwise⟩

/-- Shifting the coordinates of the places is continuous. -/
theorem continuous_shiftInf : Continuous (shiftInf 0) :=
  continuous_pi fun r => by
    cases r with
    | zero => exact continuous_const
    | succ r => exact continuous_apply r

/-- Every component of every cell of the shifted disc reaches the lower cut. -/
theorem isNoncompactTuple_shiftedTuple : IsNoncompactTuple (shiftedTuple p e) := by
  intro β s lo hi hle x hx
  let F : (ℕ → ℝ) × (Fin 2 → ℝ) → (ℕ → ℝ) × (Fin 2 → ℝ) := fun y => (shiftInf 0 y.1, y.2)
  have hsub : F '' cellFibre discIntervals ((discTuple p e).1.2 β) s lo hi ⊆
      cellFibre (shiftedTuple p e).1.1 ((shiftedTuple p e).1.2 β) s lo hi := by
    rintro _ ⟨y, ⟨⟨z, hz, hzy⟩, hbox⟩, rfl⟩
    refine ⟨⟨_, Set.mem_image_of_mem _ hz, ?_⟩, hbox⟩
    exact congrArg (fun t : TotalInf 2 0 => ((shiftInf 0 t.1, t.2) : TotalInf 2 0)) hzy
  obtain ⟨⟨_, ⟨z, hz, rfl⟩, hzx⟩, hbox⟩ := hx
  have h1 : shiftInf 0 z.1.1.1 = x.1 := congrArg (fun t : TotalInf 2 0 => t.1) hzx
  have h2 : z.1.1.2 = (x.2, s) := congrArg (fun t : TotalInf 2 0 => t.2) hzx
  have hx' : ((z.1.1.1, x.2) : (ℕ → ℝ) × (Fin 2 → ℝ)) ∈
      cellFibre discIntervals ((discTuple p e).1.2 β) s lo hi :=
    ⟨⟨z, hz, Prod.ext rfl h2⟩, hbox⟩
  obtain ⟨q, hq, hq'⟩ := isNoncompactTuple_discTuple p e β s lo hi hle _ hx'
  refine ⟨F q, ?_, hq'⟩
  have hF : Continuous F := (continuous_shiftInf.comp continuous_fst).prodMk continuous_snd
  have hFx : F (z.1.1.1, x.2) = x := Prod.ext h1 rfl
  rw [← hFx]
  exact connectedComponentIn_mono _ hsub
    (hF.continuousOn.image_connectedComponentIn_subset hx' ⟨q, hq, rfl⟩)

/-- The shifted disc is a family of round discs. -/
theorem isRoundDiscFamily_shiftedTuple :
    IsRoundDiscFamily E (shiftedTuple p e).1.1 ((shiftedTuple p e).1.2 (0 : Fin 1)) := by
  refine ⟨(isRoundDiscFamily_discTuple p e).1, fun s => ⟨shiftedPair, ![1, 0], p, e,
    isOrthonormalPair_shiftedPair, by simp, e.orthonormal, fun z hz => ⟨?_, ?_⟩⟩⟩
  · rintro ⟨z', hz', rfl⟩
    obtain ⟨s', w, a, hw, rfl⟩ := (mem_discTuple_iff p e 0 z').1 hz'
    obtain rfl : s' = s := hz
    exact ⟨w, a, hw, shift_roundPoint p e _ w a⟩
  · rintro ⟨w, a, hw, rfl⟩
    exact ⟨_, (mem_discTuple_iff p e 0 _).2 ⟨s, w, a, hw, rfl⟩, shift_roundPoint p e s w a⟩

/-- The shifted disc as a round disc. -/
def shiftedDisc : (roundDiscs E : SSet.{0}) _⦋0⦌ :=
  ⟨⟨shiftedTuple p e, isNoncompactTuple_shiftedTuple p e⟩, isRoundDiscFamily_shiftedTuple p e⟩

/-- The shifted disc leaves the plane of the first two coordinates. -/
theorem exists_mem_shiftedDisc :
    ∃ z ∈ (shiftedDisc p e).1.1.1.2 (0 : Fin 1), z.1.1.1 2 ≠ 0 := by
  refine ⟨_, ⟨_, (mem_discTuple_iff p e 0 _).2
    ⟨ExtSimplex.vertex 0, ![0, 1], 0, by norm_num, rfl⟩, rfl⟩, ?_⟩
  simp [GraphInf.shift, shiftInf, roundPoint, coordPair]

end CobordismProgram
