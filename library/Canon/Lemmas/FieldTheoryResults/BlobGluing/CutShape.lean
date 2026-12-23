/-
Gluings along an end of two pieces with product sides.
-/
import Canon.Lemmas.FieldTheoryResults.BlobGluing.PairGluing
import Canon.Lemmas.FieldTheoryResults.BlobGluing.PieceBoundary

/-!
# Cuts with product sides

A cut divides a manifold into two pieces, each with an outer part and a side next to the common
end, as at a level of a cylinder or of a collared gluing.  Splittings along a cut have boundary
values of the same form, and any two fields of this form are split along the cut after a
homeomorphism rel boundary that moves a given height function as little as wanted.

## Main definitions

* `FieldTheoryResults.BlobGluing.CutShape`: a cut with product sides.
* `FieldTheoryResults.BlobGluing.CutShape.HasValue`: the boundary values of the form wanted.

## Main results

* `FieldTheoryResults.BlobGluing.CutShape.exists_bd_of_glue`: the boundary values of the pieces.
* `FieldTheoryResults.BlobGluing.CutShape.exists_split_near`: splitting two fields by a small homeomorphism.
-/

open Set Topology BlobComplex

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {k : ℕ} {P Q Z : Manifold (k + 1)}

/-- A gluing of `P` and `Q` along an end of each, the boundary of the result being made of the two
outer parts and the joint side. -/
structure CutShape (g : Gluing (P.sum Q) Z) (A C : Manifold k) {r s t : ℝ} (h : r < s)
    (h' : s < t) where
  /-- The shape of the first piece. -/
  left : EndShape P g.seam A h
  /-- The shape of the second piece. -/
  right : EndShape Q g.seam C h'
  fst_eq : ∀ y, (g.fst y).1 = Sum.inl (left.seam y).1
  snd_eq : ∀ y, (g.snd y).1 = Sum.inr (right.seam y).1
  /-- The outer parts and the joint side, in the boundary of the glued manifold. -/
  parts : (A.sum C).sum (g.seam.side (h.trans h')) → Z.boundary
  surjective : Function.Surjective parts
  parts_inl : ∀ a, (parts (Sum.inl (Sum.inl a))).1 = g.proj (Sum.inl (left.outer a).1)
  parts_inr : ∀ c, (parts (Sum.inl (Sum.inr c))).1 = g.proj (Sum.inr (right.outer c).1)
  parts_side_left : ∀ u : g.seam.side h,
    (parts (Sum.inr (u.1, ⟨u.2.1, u.2.2.1, u.2.2.2.trans h'.le⟩))).1 =
      g.proj (Sum.inl (left.side u).1)
  parts_side_right : ∀ u : g.seam.side h',
    (parts (Sum.inr (u.1, ⟨u.2.1, h.le.trans u.2.2.1, u.2.2.2⟩))).1 =
      g.proj (Sum.inr (right.side u).1)

namespace CutShape

variable {g : Gluing (P.sum Q) Z} {A C : Manifold k} {r s t : ℝ} {h : r < s} {h' : s < t}
  (κ : CutShape g A C h h') {N : ℕ} (S : SystemOfFields (N + 1))

include κ in
/-- The gluing is one of two pieces. -/
theorem isPairGluing : IsPairGluing g :=
  ⟨fun y => ⟨_, κ.fst_eq y⟩, fun y => ⟨_, κ.snd_eq y⟩⟩

/-- The glued manifold as `P` and `Q` glued along their ends. -/
def gluedAlong : κ.left.part.GluedAlong κ.right.part where
  total := Z
  gluing := g
  seamEquiv := Homeomorph.refl _
  fst_eq := κ.fst_eq
  snd_eq := κ.snd_eq

/-- The boundary consists of the two rests. -/
theorem boundarySet_eq : Z.boundarySet = range (BoundaryPart.restsMap κ.gluedAlong) := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu⟩ := κ.surjective ⟨z, hz⟩
    have hu' : (κ.parts u).1 = z := congrArg Subtype.val hu
    rw [← hu']
    rcases u with (a | c) | ⟨b, w, hw⟩
    · exact ⟨Sum.inl (κ.left.capMap (Sum.inl a)), (κ.parts_inl a).symm⟩
    · exact ⟨Sum.inr (κ.right.capMap (Sum.inl c)), (κ.parts_inr c).symm⟩
    · rcases le_total w s with hs | hs
      · exact ⟨Sum.inl (κ.left.capMap (Sum.inr (b, ⟨w, hw.1, hs⟩))),
          (κ.parts_side_left (b, ⟨w, hw.1, hs⟩)).symm⟩
      · exact ⟨Sum.inr (κ.right.capMap (Sum.inr (b, ⟨w, hs, hw.2⟩))),
          (κ.parts_side_right (b, ⟨w, hs, hw.2⟩)).symm⟩
  · rintro ⟨v | v, rfl⟩
    · obtain ⟨a | u, rfl⟩ := κ.left.capMap_surjective v
      exacts [κ.parts_inl a ▸ (κ.parts _).2, κ.parts_side_left u ▸ (κ.parts _).2]
    · obtain ⟨c | u, rfl⟩ := κ.right.capMap_surjective v
      exacts [κ.parts_inr c ▸ (κ.parts _).2, κ.parts_side_right u ▸ (κ.parts _).2]

/-- The boundary value `z` has the values `a` and `c` on the outer parts and the product of `d`
on the side, and `a` and `c` restrict to `d`. -/
def HasValue (hk : k ≤ N + 1) (d : S.BoundaryValue g.seam) (a : S.Field A) (c : S.Field C)
    (z : S.Field Z.boundary) : Prop :=
  CornerValue S κ.left.corner d a ∧ CornerValue S κ.right.corner d c ∧
    S.Assembles κ.parts
      (S.sumEquiv _ _ (S.sumEquiv A C (a, c), S.sideField g.seam hk d (h.trans h'))) z

/-- A boundary value of this form is glued from the fields on the two rests. -/
theorem HasValue.exists_rests {hk : k ≤ N + 1} {d : S.BoundaryValue g.seam} {a : S.Field A}
    {c : S.Field C} {z : S.Field Z.boundary} (hz : κ.HasValue S hk d a c z) :
    ∃ cP cQ, S.Assembles κ.left.capMap (S.sumEquiv _ _ (a, S.sideField g.seam hk d h)) cP ∧
      S.Assembles κ.right.capMap (S.sumEquiv _ _ (c, S.sideField g.seam hk d h')) cQ ∧
      κ.left.part.Restricts d cP ∧ κ.right.part.Restricts d cQ ∧
      S.Assembles (restsTo κ.gluedAlong κ.boundarySet_eq) (S.sumEquiv _ _ (cP, cQ)) z := by
  obtain ⟨ha, hc, H⟩ := hz
  obtain ⟨cP, hcP, hP⟩ := κ.left.exists_capField S hk d a ha
  obtain ⟨cQ, hcQ, hQ⟩ := κ.right.exists_capField S hk d c hc
  obtain ⟨hR, hproj, hval⟩ := exists_restsSequence S hk κ.gluedAlong κ.boundarySet_eq
  obtain ⟨z', hz'⟩ := hval d cP cQ hP hQ
  have hid := SystemOfFields.Assembles.homeo (S := S) (Homeomorph.refl (A.sum C))
    (S.sumEquiv A C (a, c))
  rw [S.map_refl] at hid
  have hcomb := ((S.assembles_shuffle a (S.sideField g.seam hk d h) c
    (S.sideField g.seam hk d h')).comp
      (hid.sum (S.assembles_side g.seam hk d h h'))).comp H
  have hR' : S.Assembles (restsTo κ.gluedAlong κ.boundarySet_eq) (S.sumEquiv _ _ (cP, cQ)) z' :=
    ⟨hR, hproj, hz'⟩
  obtain rfl : z' = z := ((hcP.sum hcQ).comp hR').unique (hcomb.congr_map fun u => by
    rcases u with (u | u) | (u | u)
    exacts [Subtype.ext (κ.parts_inl u), Subtype.ext (κ.parts_side_left u),
      Subtype.ext (κ.parts_inr u), Subtype.ext (κ.parts_side_right u)])
  exact ⟨cP, cQ, hcP, hcQ, hP, hQ, hR'⟩

/-- The pieces of a field with such a boundary value have the same outer values, product sides
and one field on the common end, which restricts to `d`. -/
theorem exists_bd_of_glue {hk : k ≤ N + 1} {d : S.BoundaryValue g.seam} {a : S.Field A}
    {c : S.Field C} {x : S.Field P} {y : S.Field Q} {w : S.Field Z}
    (hw : κ.HasValue S hk d a c (S.bd w)) (hxy : S.glue g (S.sumEquiv P Q (x, y)) = some w) :
    ∃ e, S.HasBoundary e d ∧
      S.Assembles κ.left.parts
        (S.sumEquiv _ _ (S.sumEquiv _ _ (a, e), S.sideField g.seam hk d h)) (S.bd x) ∧
      S.Assembles κ.right.parts
        (S.sumEquiv _ _ (S.sumEquiv _ _ (c, e), S.sideField g.seam hk d h')) (S.bd y) := by
  obtain ⟨cP, cQ, hcP, hcQ, hP, hQ, hR⟩ := hw.exists_rests
  obtain ⟨e, he, hx, hy⟩ := FieldTheoryResults.BlobGluing.exists_bd_of_glue S hk g κ.left.part κ.right.part
    κ.fst_eq κ.snd_eq (fR := restsTo κ.gluedAlong κ.boundarySet_eq) (fun _ => rfl) hP hQ hxy hR
  exact ⟨e, he, κ.left.assembles_parts S hk hcP hx, κ.right.assembles_parts S hk hcQ hy⟩

include κ in
/-- Two fields with boundary values of this form are both split along the cut after one
homeomorphism that fixes the boundary and moves heights by less than `ε`. -/
theorem exists_split_near {hk : k ≤ N + 1} (η : C(Z, ℝ)) {ε : ℝ} (hε : 0 < ε)
    {d : S.BoundaryValue g.seam} {a a' : S.Field A} {c c' : S.Field C} {w w' : S.Field Z}
    (hw : κ.HasValue S hk d a c (S.bd w)) (hw' : κ.HasValue S hk d a' c' (S.bd w')) :
    ∃ f : Z ≃ₜ Z, (∀ z ∈ Z.boundarySet, f z = z) ∧ (∀ z, |η (f z) - η z| < ε) ∧
      (∃ x y, S.glue g (S.sumEquiv P Q (x, y)) = some (S.map f w)) ∧
      ∃ x y, S.glue g (S.sumEquiv P Q (x, y)) = some (S.map f w') := by
  obtain ⟨cP, cQ, -, -, hP, hQ, hR⟩ := hw.exists_rests
  obtain ⟨cP', cQ', -, -, hP', hQ', hR'⟩ := hw'.exists_rests
  obtain ⟨hp, hpproj, -⟩ := exists_partSequence S hk κ.left.part d cP hP
  obtain ⟨hq, hqproj, -⟩ := exists_partSequence S hk κ.right.part d cQ hQ
  obtain ⟨h₀, hproj₀, hval₀⟩ := exists_restsSequence S hk κ.gluedAlong κ.boundarySet_eq
  have key : ∀ cP cQ z, κ.left.part.Restricts d cP → κ.right.part.Restricts d cQ →
      S.Assembles (restsTo κ.gluedAlong κ.boundarySet_eq) (S.sumEquiv _ _ (cP, cQ)) z →
        S.glueAlong h₀ (S.sumEquiv _ _ (cP, cQ)) = some z := fun cP cQ z hP hQ hR => by
    obtain ⟨z', hz'⟩ := hval₀ d cP cQ hP hQ
    rw [hz', hR.unique ⟨h₀, hproj₀, hz'⟩]
  have hdense := S.exists_dense_splittable_rel g _ (cutSequence hp hq) h₀
    (fun u => cutSequence_seams κ.fst_eq κ.snd_eq hpproj hqproj u)
    (fun u => (congrArg Subtype.val (hproj₀ u)).trans
      (congrArg g.proj (cutSequence_rests hpproj hqproj u)).symm)
    2 ![w, w'] ![S.sumEquiv _ _ (cP, cQ), S.sumEquiv _ _ (cP', cQ')] (fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact key cP cQ _ hP hQ hR
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact key cP' cQ' _ hP' hQ' hR')
  let O : Set {f : C(Z, Z) // IsHomeomorph f ∧ ∀ p : Z.boundary, f p.1 = p.1} :=
    {f | ∀ z, |η (f.1 z) - η z| < ε}
  have hO : IsOpen O := by
    have : O = (fun f : {f : C(Z, Z) // IsHomeomorph f ∧ ∀ p : Z.boundary, f p.1 = p.1} =>
        η.comp f.1) ⁻¹' Metric.ball η ε := by
      ext f
      refine Iff.trans ?_ (ContinuousMap.dist_lt_iff hε).symm
      exact forall_congr' fun z => (Iff.of_eq (by rw [Real.dist_eq]; rfl))
    rw [this]
    exact Metric.isOpen_ball.preimage
      ((ContinuousMap.continuous_postcomp η).comp continuous_subtype_val)
  obtain ⟨f, hf, hfO⟩ := hdense.exists_mem_open hO
    ⟨⟨ContinuousMap.id Z, IsHomeomorph.id, fun _ => rfl⟩,
      show ∀ z, |η z - η z| < ε from fun z => by simpa using hε⟩
  let F : Z ≃ₜ Z := f.2.1.homeomorph
  have hF : ∀ v, (∃ x, (S.glue g x).bind (fun z => some (S.map F z)) = some v) →
      ∃ x y, S.glue g (S.sumEquiv P Q (x, y)) = some (S.map F.symm v) := by
    rintro v ⟨x, hx⟩
    obtain ⟨z, hz, hzv⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨⟨x, y⟩, rfl⟩ := (S.sumEquiv P Q).surjective x
    rw [← Option.some.inj hzv, S.map_symm']
    exact ⟨x, y, hz⟩
  refine ⟨F.symm, fun z hz => ?_, fun z => ?_, hF w (hf 0), hF w' (hf 1)⟩
  · exact F.injective ((F.apply_symm_apply z).trans (f.2.2 ⟨z, hz⟩).symm)
  · have hz := hfO (F.symm z)
    rw [show f.1 (F.symm z) = z from F.apply_symm_apply z] at hz
    rwa [abs_sub_comm]

end CutShape

end FieldTheoryResults.BlobGluing

end
