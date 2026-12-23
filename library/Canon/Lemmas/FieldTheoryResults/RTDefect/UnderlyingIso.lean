/-
Isomorphisms and realisations of the underlying complexes.
-/
import Canon.DefectTQFT.RTDefect.Surface
import Canon.Lemmas.DefectTQFT.Bord.IsoComp

/-!
# The underlying complex of a stratified complex

The underlying complex has the simplices and the signs of the simplices of the greatest dimension,
so an isomorphism is one of the underlying complexes and a realisation one of the underlying
complex.

## Main results

* `FieldTheoryResults.RTDefect.isoUnderlying`: the isomorphism of the underlying complexes.
* `FieldTheoryResults.RTDefect.isRealisation_underlying`: realisations of underlying complexes.
-/

open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The underlying complex has the same simplices. -/
theorem faces_underlying (P : StratifiedComplex L c) : P.underlying.faces = P.faces := by
  ext s
  simp [mem_faces, underlying]

/-- The underlying complex has the same vertices. -/
theorem vertexFinset_underlying (P : StratifiedComplex L c) :
    P.underlying.vertexFinset = P.vertexFinset := by
  ext v
  simp [vertexFinset, vertices, faces_underlying]

/-- The underlying complex has the same supports. -/
theorem support_underlying (P : StratifiedComplex L c) (w : ℕ → ℝ) :
    P.underlying.support w = P.support w := by
  simp [support, vertexFinset_underlying]

/-- The underlying complex has the same points. -/
theorem points_underlying (P : StratifiedComplex L c) : P.underlying.points = P.points := by
  ext w
  simp [points, support_underlying, faces_underlying, vertexFinset_underlying]

/-- A simplex top in the underlying complex is top in its stratum, with the same sign. -/
theorem isTop_of_underlying {s : Finset ℕ} (h : P.underlying.IsTop s) :
    P.IsTop s ∧ P.underlying.orient s = P.orient s := by
  obtain ⟨a, ha, hc⟩ := h
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 ha
  have hle := P.card_le hb
  have := b.1.is_le
  simp only [Fin.val_last] at hc
  refine ⟨⟨b, hb, by omega⟩, ?_⟩
  simp only [underlying, topOrient]
  exact if_pos ⟨_, ha, by simpa using hc⟩

/-- An isomorphism as one of the underlying complexes. -/
def isoUnderlying (e : Iso P Q) : Iso P.underlying Q.underlying where
  toHomeomorph := (Homeomorph.setCongr (points_underlying P)).trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (points_underlying Q)).symm)
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL (Homeomorph.setCongr (points_underlying P) x)
    exact ⟨_, (Homeomorph.setCongr (points_underlying P)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  isPL_symm x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (Homeomorph.setCongr (points_underlying Q) x)
    exact ⟨_, (Homeomorph.setCongr (points_underlying Q)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  labelAt_eq x := by
    have h := e.labelAt_eq (Homeomorph.setCongr (points_underlying P) x)
    simp only [labelAt, support_underlying] at h ⊢
    exact congrArg (Option.map fun _ => (⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{u} n i)) h
  orientation_eq s t k hs ht p hsT htT hps hpt ha h0 h0' := by
    rw [(isTop_of_underlying hsT).2, (isTop_of_underlying htT).2]
    refine e.orientation_eq s t k hs ht
      (fun a => Homeomorph.setCongr (points_underlying P) (p a))
      (isTop_of_underlying hsT).1 (isTop_of_underlying htT).1
      (fun a => (support_underlying P _).symm.trans_subset (hps a))
      (fun a => (support_underlying Q _).symm.trans_subset (hpt a)) (fun w hw => ?_) h0 h0'
    obtain ⟨x, hx, hx'⟩ := ha w hw
    exact ⟨Homeomorph.setCongr (points_underlying P) x, hx, hx'⟩

/-- Equal complexes are isomorphic by the identity of the points. -/
theorem exists_iso_of_eq {P Q : StratifiedComplex L c} (h : P = Q) :
    ∃ e : Iso P Q, ∀ z, (e.toHomeomorph z).1 = z.1 := by
  subst h
  exact ⟨Iso.refl P, fun z => rfl⟩

/-- A realisation in an oriented three-manifold is one of the underlying complex. -/
theorem isRealisation_underlying {L : Fin 4 → Type u} {P : StratifiedComplex L 0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I 1 X] {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
    {o : Manifold.Orientation I X} (h : IsRealisation P T v o 3) :
    IsRealisation P.underlying T v o 3 := by
  obtain ⟨hc, hv, hf, hr, hsign⟩ := h
  refine ⟨hc, hv, fun s => by rw [hf, faces_underlying], by simpa [faces_underlying] using hr,
    fun a ha has => ?_⟩
  have hcard : (Finset.univ.image (v ∘ a)).card = 4 := by
    rw [Finset.card_image_of_injective _ ha.injective, Finset.card_univ, Fintype.card_fin]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (mem_faces.1 (Finset.image_image (s := Finset.univ) (f := a) (g := v) ▸ (hf _).1 has))
  have htop : P.underlying.IsTop (Finset.univ.image (v ∘ a)) :=
    ⟨_, by simp only [underlying, hb]; rfl, by simp [hcard]⟩
  rw [(isTop_of_underlying htop).2]
  exact hsign a ha has

end FieldTheoryResults.RTDefect

end
