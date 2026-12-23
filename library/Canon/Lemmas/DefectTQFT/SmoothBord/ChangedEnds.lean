/-
Triangulations of labelled bordisms with other triangulations of the ends.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.CollaredTriangulation
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Changing the triangulations of the ends

An isomorphism of complexes that triangulate a manifold gives, by its mapping cylinder, a complex
that triangulates the cylinder with both of them at the ends.  So whether a bordism has a
triangulation does not depend on the complexes chosen at its ends.

## Main results

* `DefectTQFT.Prebordism.exists_isTriangulation_mapCylinder`
* `DefectTQFT.Prebordism.IsTriangulation.exists_of_iso`
-/

noncomputable section

universe u

namespace DefectTQFT.Prebordism

open OrientedStratified StratifiedComplex FurtherTheory.RTDefect FurtherTheory.PointDefects

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M M' N N' : DefectObj D} {X Y : DecoratedClosed F}

/-- The mapping cylinder of an isomorphism triangulates the cylinder. -/
theorem exists_isTriangulation_mapCylinder (e : Iso M.complex N.complex)
    {b : N.complex.Space ≃ₜ Y.carrier} (hb : IsLabelledTriangulation N.complex Y.strat Y.label b) :
    ∃ (U : DefectBordism M N) (k : _), U.toPrebordism.IsTriangulation
      (.cylinder Y.toLabelledClosed) (e.toHomeomorph.trans b) b k := by
  obtain ⟨U, E, hi, ho⟩ := exists_mapCylinder e
  obtain ⟨k, hk⟩ := exists_isTriangulation_cylinder hb
  have key : ∀ {K : DefectObj D} {m m' : ℕ → ℕ} {g : K.complex.Space → N.complex.Space},
      Marks K.complex U.complex m → IsAlong (R := K.complex) (R' := N.complex) E m m' g →
      ∀ (x : K.complex.Space) (y : (LabelledBord.cylinder Y.toLabelledClosed).carrier),
        (k.symm y).1 = markPoint m' N.complex.vertexFinset (g x).1 →
        (((E.toHomeomorph.trans k).symm) y).1 = markPoint m K.complex.vertexFinset x.1 := by
    intro K m m' g hm hE x y hy
    obtain ⟨z, hz⟩ := hm.exists_point x
    rw [← hz]
    exact congrArg Subtype.val
      (E.toHomeomorph.symm_apply_eq.2 (Subtype.ext (hy.trans (hE x z hz).symm)))
  refine ⟨U, E.toHomeomorph.trans k, hk.toIsLabelledTriangulation.trans_iso
    (fun x => ⟨_, rfl, (DecoratedBord.cylinder Y).mem_stratum x⟩) E,
    fun x => key ⟨U.injOn_in, fun s hs => ?_⟩ hi x _ (hk.symm_in _),
    fun x => key ⟨U.injOn_out, fun s hs => ?_⟩ ho x _ (hk.symm_out _)⟩
  · exact image_in_mem_faces U.hasEnds hs
  · exact image_out_mem_faces U.hasEnds hs

/-- **Change of ends.**  A bordism triangulated by a complex with some complexes at its ends is
triangulated by one with isomorphic complexes there. -/
theorem IsTriangulation.exists_of_iso {W : Prebordism M' N'} (hW : W.HasEnds)
    {B : DecoratedBord X Y} (e : Iso M.complex M'.complex) (f : Iso N'.complex N.complex)
    {a : M'.complex.Space ≃ₜ X.carrier} {b : N.complex.Space ≃ₜ Y.carrier}
    (ha : IsLabelledTriangulation M'.complex X.strat X.label a)
    (hb : IsLabelledTriangulation N.complex Y.strat Y.label b) {h : W.complex.Space ≃ₜ B.carrier}
    (ht : W.IsTriangulation B.toLabelledBord a (f.toHomeomorph.trans b) h) :
    ∃ (V : Prebordism M N) (k : _), V.HasEnds ∧
      V.IsTriangulation B.toLabelledBord (e.toHomeomorph.trans a) b k := by
  obtain ⟨U, k, hk⟩ := exists_isTriangulation_mapCylinder e ha
  obtain ⟨V, l, hl⟩ := exists_isTriangulation_mapCylinder f hb
  have hX := (DecoratedBord.cylinder X).mem_stratum
  have hY := (DecoratedBord.cylinder Y).mem_stratum
  obtain ⟨p, hp⟩ := hk.comp U.hasEnds hW hX B.mem_stratum hX ha ht
  obtain ⟨q, hq⟩ := hp.comp (U.hasEnds.comp hW) V.hasEnds
    (((DecoratedBord.cylinder X).comp (.cylinder X)).comp B).mem_stratum hY hY
    (hb.trans_iso Y.mem_stratum f) hl
  have E := LabelledBord.equiv_equivalence (M := X.toLabelledClosed) (N := Y.toLabelledClosed)
  obtain ⟨r, hr⟩ := hq.of_equiv (E.trans (LabelledBord.comp_cylinder _)
    (E.trans (LabelledBord.comp_cylinder _) (E.trans (LabelledBord.comp_congr
      (LabelledBord.cylinder_comp _) (E.refl B.toLabelledBord))
        (LabelledBord.cylinder_comp B.toLabelledBord))))
  exact ⟨_, r, (U.hasEnds.comp hW).comp V.hasEnds, hr⟩

end DefectTQFT.Prebordism
