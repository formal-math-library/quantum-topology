/-
Orientations of manifolds by the signs of their triangulations.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Orbifold.TriangulationSign
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.FaceSigns
import Canon.Lemmas.FurtherTheory.RTDefect.Suspension
import Canon.Lemmas.FurtherTheory.SurfaceDual.EndSigns
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.Triangulation.SignedChainOrientation

/-!
# Realisations of complexes in smooth manifolds

A complex with oriented simplices that triangulates a smooth manifold orients it, if the signs
cancel at the faces inside.

## Main results

* `DefectTQFT.RTDefect.exists_orientation_isRealisation`.
-/

open AlgebraicTopology Module Finset DefectTQFT DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

namespace TriangulationB.IsOfClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {T : TriangulationB M} {d : ℕ} {o : Manifold.Orientation I M} {ε : T.Simplex (d + 1) → ℤˣ}

/-- The signs that make a fundamental cycle tell whether the increasing order of the vertices is
positive. -/
theorem sign_eq_one_iff_isPositiveOrdering (hT : T.IsOfClass I 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex (d + 1)) :
    ε s = 1 ↔ T.IsPositiveOrdering o s.vertex := by
  constructor
  · intro h
    refine ⟨s.vertex.injective, (Finset.image_orderEmbOfFin_univ s.1 s.2.2).symm ▸ s.2.1,
      fun t => s.toSingular (barycentric t), fun t => rfl, fun t => ?_⟩
    obtain ⟨b, hb⟩ := hT.exists_edgeBasis hε.1 s t
    exact (preservesAt_iff_orientation_eq hε.1 hb).2 ((hT.sign_eq_one_iff hε s t hb).1 h)
  · rintro ⟨-, _, F, hF, hpres⟩
    obtain rfl : F = fun t => s.toSingular (barycentric t) := funext hF
    obtain ⟨t⟩ : Nonempty (openSimplex (d + 1)) :=
      ⟨⟨WithLp.toLp 2 fun _ => 1 / ((d + 1 : ℕ) + 1 : ℝ), fun i => by positivity, by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith⟩⟩
    obtain ⟨b, hb⟩ := hT.exists_edgeBasis hε.1 s t
    exact (hT.sign_eq_one_iff hε s t hb).2 ((preservesAt_iff_orientation_eq hε.1 hb).1 (hpres t))

/-- They are the signs of the top simplices. -/
theorem hasSimplexSign_iff (hT : T.IsOfClass I 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex (d + 1)) (e : ℤˣ) :
    HasSimplexSign T o s.vertex e ↔ ε s = e := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [HasSimplexSign, if_pos rfl, hT.sign_eq_one_iff_isPositiveOrdering hε]
  · have h : Manifold.IsFundamentalCycle (-o) (T.signedChain (-ε)) := by
      convert hε.neg_orientation using 1
      simp [signedChain]
    rw [HasSimplexSign, if_neg (by decide), ← hT.sign_eq_one_iff_isPositiveOrdering h, Pi.neg_apply,
      neg_eq_iff_eq_neg]

end TriangulationB.IsOfClass

namespace DefectTQFT.RTDefect

universe u

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {P : StratifiedComplex L c}
  {T : TriangulationB X} {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation I X} {d : ℕ}

/-- A complex with vertices in order triangulates an oriented manifold if its signs make a
fundamental cycle. -/
theorem isRealisation_of_isFundamentalCycle (hT : TriangulationB.IsOfClass I 1 T)
    (hv : StrictMono v) (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces)
    (hr : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v)
    (ho : Manifold.IsFundamentalCycle o
      (T.signedChain fun s : T.Simplex (d + 1) => P.orient (s.1.image v))) :
    IsRealisation P T v o (d + 1) := by
  refine ⟨hT, hv.injective, hf, hr, fun a ha hs => ?_⟩
  have ha' : StrictMono a := fun i j h => hv.lt_iff_lt.1 (ha h)
  let s : T.Simplex (d + 1) := ⟨Finset.univ.image a, hs, by
    rw [Finset.card_image_of_injective _ ha'.injective, Finset.card_univ, Fintype.card_fin]⟩
  have hsa : a = s.vertex := Finset.orderEmbOfFin_unique s.2.2
    (fun i => Finset.mem_image_of_mem a (Finset.mem_univ i)) ha'
  rw [hsa, hT.hasSimplexSign_iff ho, ← Finset.image_image, ← hsa]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace H X]
  [IsManifold I 1 X] in
/-- The chain of the signs of a complex is a cycle modulo each set that holds all simplices of
codimension one without two cofaces with opposite signs. -/
theorem singularChainBoundary_signedChain_mem (hn : d + 1 + c = n) (hv : StrictMono v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces)
    (hr : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v) {B : Set X}
    (hbd : ∀ t : T.Simplex d, P.underlying.HasTwoCofaces (t.1.image v) ∨
      Set.range t.toSingular ⊆ B) :
    singularChainBoundary X (d + 1)
      (T.signedChain fun s : T.Simplex (d + 1) => P.orient (s.1.image v)) ∈
        singularChainsIn X B d := by
  have hP := StratifiedComplex.faces_underlying P
  have hε : (fun s : T.Simplex (d + 1) => P.orient (s.1.image v)) =
      fun s : T.Simplex (d + 1) => P.underlying.orient (s.1.image v) := funext fun s => by
    refine (StratifiedComplex.orient_underlying ?_).2.symm
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (StratifiedComplex.mem_faces.1
      (hP.ge ((hf _).1 s.2.1)))
    refine ⟨x, hx, ?_⟩
    rw [Finset.card_image_of_injective _ hv.injective, s.2.2, x.2.2, Fin.val_last]
    omega
  rw [TriangulationB.singularChainBoundary_signedChain]
  refine Submodule.sum_mem _ fun t _ => ?_
  rcases hbd t with h | h
  · have h0 := h.faceCoefficient_eq_zero (T := T) hv (by rwa [hP]) (by rwa [hP])
    rw [← hε] at h0
    exact (congrArg _ h0).trans (Finsupp.single_zero _) ▸ Submodule.zero_mem _
  · refine single_mem_singularChainsIn_of_forall_mem _ (fun p => ?_) _
    rw [TriangulationB.Simplex.toMap_toSSet]
    exact h ⟨p, rfl⟩

/-- **The orientation of a realised complex.**  A complex that triangulates a manifold triangulates
it with one of its orientations, if every simplex of codimension one has two cofaces with opposite
signs or lies in the boundary. -/
theorem exists_orientation_isRealisation (hn : d + 1 + c = n) (hE : finrank ℝ E = d + 1)
    (hT : TriangulationB.IsOfClass I 1 T) (hv : StrictMono v)
    (hf : ∀ s, s ∈ T.faces ↔ s.image v ∈ P.faces)
    (hr : ∀ t ∈ P.faces, (t : Set ℕ) ⊆ Set.range v)
    (hbd : ∀ t : T.Simplex d, P.underlying.HasTwoCofaces (t.1.image v) ∨
      Set.range t.toSingular ⊆ I.boundary X) :
    ∃ o : Manifold.Orientation I X, IsRealisation P T v o (d + 1) := by
  obtain ⟨o, ho⟩ := TriangulationB.exists_orientation_isFundamentalCycle hE
    (singularChainBoundary_signedChain_mem hn hv hf hr hbd)
  exact ⟨o, isRealisation_of_isFundamentalCycle hT hv hf hr ho⟩

end DefectTQFT.RTDefect
