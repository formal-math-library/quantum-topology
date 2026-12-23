/-
Other triangulations of realised complexes.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Realised.Orientation
import Canon.Lemmas.DefectTQFT.RTDefect.SortedSurface
import Canon.Lemmas.FurtherTheory.PointDefects.Raise
import Canon.Lemmas.FurtherTheory.PointDefects.StarComplement
import Canon.Lemmas.FurtherTheory.RTDefect.LinearRealisation

/-!
# Realised complexes with other labels and names

A complex that triangulates an oriented manifold still does so without its labels and with its
vertices renamed, every point at its place, and its signs make a fundamental cycle.

## Main results

* `DefectTQFT.RTDefect.IsRealisation.isFundamentalCycle`.
* `DefectTQFT.RTDefect.IsRealisation.underlying`.
* `DefectTQFT.RTDefect.exists_isRealisation_map`.
-/

open Module DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open FieldTheoryResults.RTDefect (readCoords realise realise_eq)

universe u

namespace DefectTQFT.RTDefect

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {P : StratifiedComplex L c}
  {T : TriangulationB X} {v : Fin T.numVertices → ℕ} {o : Manifold.Orientation I X} {d : ℕ}

/-- The signs of a realised complex make a fundamental cycle. -/
theorem IsRealisation.isFundamentalCycle [FiniteDimensional ℝ E] (h : IsRealisation P T v o (d + 1))
    (hv : StrictMono v) (hE : finrank ℝ E = d + 1) : Manifold.IsFundamentalCycle o
      (T.signedChain fun s : T.Simplex (d + 1) => P.orient (s.1.image v)) := by
  obtain ⟨ε, hε⟩ := h.1.exists_signedChain_isFundamentalCycle o hE
  convert hε with s
  have hs : Finset.univ.image s.vertex = s.1 := Finset.image_orderEmbOfFin_univ s.1 s.2.2
  have := h.2.2.2.2 s.vertex (hv.comp s.vertex.strictMono) (hs ▸ s.2.1)
  rw [h.1.hasSimplexSign_iff hε] at this
  rw [this, ← Finset.image_image, hs]

/-- The underlying manifold of a realised complex is realised. -/
theorem IsRealisation.underlying (h : IsRealisation P T v o d) (hd : d + c = n) :
    IsRealisation P.underlying T v o d := by
  have hP := faces_underlying P
  refine ⟨h.1, h.2.1, fun s => hP ▸ h.2.2.1 s, fun t ht => h.2.2.2.1 t (hP ▸ ht), fun a ha hs => ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (hP.ge ((h.2.2.1 _).1 hs)))
  rw [Finset.image_image] at hx
  rw [(orient_underlying ⟨x, hx, ?_⟩).2]
  · exact h.2.2.2.2 a ha hs
  · rw [Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin, x.2.2,
      Fin.val_last]
    omega

/-- The underlying manifold is realised at the same points. -/
theorem realise_underlying (h : IsRealisation P T v o d) (hd : d + c = n) (y : P.underlying.Space)
    (x : P.Space) (hxy : y.1 = x.1) : realise (h.underlying hd) y = realise h x :=
  (realise_eq _ y (readCoords h x) fun i => congrFun hxy.symm (v i)).trans
    (realise_eq h x _ fun _ => rfl).symm

/-- The vertices of the triangulation of a realised complex may be numbered in the order of their
names. -/
theorem exists_strictMono_isRealisation (h : IsRealisation P T v o d) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ) (h' : IsRealisation P T' v' o d),
      StrictMono v' ∧ ∀ x, realise h' x = realise h x := by
  obtain ⟨T', v', hv', h', hp⟩ :=
    exists_sorted_triangulation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  refine ⟨T', v', h', hv', fun x => ?_⟩
  obtain ⟨y', hy', hy⟩ := hp (readCoords h x)
  refine (realise_eq h' x y' fun a => ?_).trans hy
  obtain ⟨i, hi, hi'⟩ := hy' a
  rw [hi', hi]
  rfl

/-- A realised complex is realised with its vertices renamed. -/
theorem exists_isRealisation_map (h : IsRealisation P T v o d) (hd : d + c = n) {f : ℕ → ℕ}
    (hf : Set.InjOn f P.vertices) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ)
      (h' : IsRealisation (P.map f) T' v' o d), StrictMono v' ∧
        ∀ x y, y.1 = markPoint f P.vertexFinset x.1 → realise h' y = realise h x := by
  obtain ⟨e, he⟩ := exists_iso_map P hf
  obtain ⟨T₀, v₀, h₀, hx₀⟩ := exists_isRealisation_of_linear h hd e.symm
    (g := fun p => Pi.single (Function.invFunOn f P.vertices p) 1) fun y => by
      obtain ⟨x, rfl⟩ := e.toHomeomorph.surjective y
      rw [FurtherTheory.PointDefects.evalAt_eq_of_markPoint (fun u hu => subset_vertexFinset
        ((mem_faces_map hf).2 ⟨{u}, mem_vertexFinset.1 hu, rfl⟩)
          (Finset.mem_image_of_mem f (Finset.mem_singleton_self u))) (he x)]
      refine (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply x)).trans (funext fun u => ?_)
      have hinv : ∀ v ∈ P.vertexFinset, Function.invFunOn f P.vertices (f v) = v := fun v hv =>
        hf.leftInvOn_invFunOn (mem_vertexFinset.1 hv)
      rw [Finset.sum_apply, Finset.sum_congr rfl fun v hv => by rw [hinv v hv]]
      by_cases hu : u ∈ P.vertexFinset
      · rw [Finset.sum_eq_single_of_mem u hu fun v _ hv => by simp [hv.symm]]
        simp
      · rw [x.2.2.1 u hu]
        refine (Finset.sum_eq_zero fun v hv => ?_).symm
        have hne : u ≠ v := fun h => hu (h ▸ hv)
        simp [hne]
  obtain ⟨T', v', h', hv', hx'⟩ := exists_strictMono_isRealisation h₀
  refine ⟨T', v', h', hv', fun x y hy => ?_⟩
  obtain rfl : e.toHomeomorph x = y := Subtype.ext ((he x).trans hy.symm)
  rw [hx', hx₀]
  exact congrArg (realise h) (e.toHomeomorph.symm_apply_apply x)

end DefectTQFT.RTDefect
