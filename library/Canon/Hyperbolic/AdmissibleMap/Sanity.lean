/-
Tests for quasiconformal and admissible maps of hyperbolic manifolds.
-/
import Canon.Hyperbolic.AdmissibleMap
import Canon.Lemmas.Hyperbolic.AdmissibleExamples
import Canon.Lemmas.Hyperbolic.PathDistanceTopology

/-!
# Tests for quasiconformal and admissible maps

* Quasiconformal: a map that keeps distances is; a bend of the hyperbolic line by the factor
  three is, and has dilatation three at its corner; `x ↦ x²` on one side is not.
* Isometries inducing the same isomorphism: the identity is one for itself; the translation of the line is for the identity although
  it moves every point; the identity is for the stretch by two, and not conversely; the shift of
  a ray into itself is not, being not onto; the reflection of the circle is not admissible for
  the identity, as it inverts the fundamental group.
-/

noncomputable section

namespace Hyperbolic.AdmissibleMapTests

open AdmissibleExamples GeodesicCircle Filter
open scoped ENNReal Topology

section General

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The distance of a manifold gives the topology of the manifold. -/
theorem topology_metrized_eq (S : ManifoldStructure d M) :
    (UniformSpace.toTopologicalSpace : TopologicalSpace S.Metrized) = ‹TopologicalSpace M› :=
  TopologicalSpace.ext_nhds fun x => S.nhds_metrized_eq x

/-- The homeomorphisms for the path distances are the homeomorphisms of the manifolds. -/
theorem isHomeomorph_metrized_iff (S : ManifoldStructure d M) (T : ManifoldStructure d N)
    (f : M → N) :
    IsHomeomorph (X := S.Metrized) (Y := T.Metrized) f ↔ IsHomeomorph f := by
  change @IsHomeomorph M N
    (UniformSpace.toTopologicalSpace : TopologicalSpace S.Metrized)
    (UniformSpace.toTopologicalSpace : TopologicalSpace T.Metrized) f ↔ _
  rw [topology_metrized_eq, topology_metrized_eq]

/-- The quotient `0 / 0` counting as zero, a surjection that keeps distances is quasiconformal. -/
theorem isQuasiconformal_of_pathEDist_eq (S : ManifoldStructure d M) (T : ManifoldStructure d N)
    {g : M → N} (hs : Function.Surjective g)
    (hg : ∀ a b, T.pathEDist (g a) (g b) = S.pathEDist a b) :
    S.IsQuasiconformal T g := by
  have hM : T2Space M := S.t2Space
  have : T2Space S.Metrized := by
    change @T2Space M (UniformSpace.toTopologicalSpace : TopologicalSpace S.Metrized)
    rwa [topology_metrized_eq]
  have hi : Isometry (show S.Metrized → T.Metrized from g) := hg
  refine ⟨isHomeomorph_iff_isEmbedding_surjective.2
    ⟨hi.isUniformInducing.isInducing.isEmbedding, hs⟩, 1, fun p => limsup_le_of_le (h := Eventually.of_forall fun s => ?_)⟩
  have he : ∀ q : S.Metrized, edist p q = ENNReal.ofReal s →
      edist (α := T.Metrized) (g p) (g q) = ENNReal.ofReal s := fun q hq => (hg p q).trans hq
  refine (ENNReal.div_le_div (iSup₂_le fun q hq => (he q hq).le)
    (le_iInf₂ fun q hq => (he q hq).ge)).trans ?_
  rw [ENNReal.ofReal_one]
  exact ENNReal.div_self_le_one

/-- The identity is admissible for itself. -/
theorem isAdmissible_id [Nonempty M] (S : ManifoldStructure d M) :
    S.IsIsometryInducingSameIso S (ContinuousMap.id M) (ContinuousMap.id M) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  refine ⟨Function.surjective_id, fun _ _ => rfl, x, x, MulEquiv.refl _, ?_⟩
  have h : FundamentalGroup.IsRealizedBy (MulEquiv.refl (FundamentalGroup M x)).toMonoidHom
      (ContinuousMap.id M) := by
    refine ⟨Path.refl x, fun α => ?_⟩
    simp [Path.Homotopic.Quotient.mk_trans, Path.refl_symm]
  exact ⟨h, h⟩

/-- An admissible map separates points at positive distance. -/
theorem ne_of_pathEDist_ne_zero {S : ManifoldStructure d M} {T : ManifoldStructure d N}
    {f g : C(M, N)} (h : S.IsIsometryInducingSameIso T f g) {a b : M} (hab : S.pathEDist a b ≠ 0) :
    g a ≠ g b :=
  fun e => hab (by rw [← h.2.1 a b, e, ManifoldStructure.pathEDist_self])

/-- A map and one admissible for it send some point into one path component. -/
theorem exists_joined {S : ManifoldStructure d M} {T : ManifoldStructure d N}
    {f g : C(M, N)} (h : S.IsIsometryInducingSameIso T f g) : ∃ x, Joined (f x) (g x) := by
  obtain ⟨-, -, x, y, φ, ⟨γ, -⟩, ⟨δ, -⟩⟩ := h
  exact ⟨x, ⟨γ.trans δ.symm⟩⟩

end General

/-- Between simply connected spaces every map realises the one isomorphism. -/
theorem isRealizedBy_of_simplyConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] {x : X} {y : Y}
    (φ : FundamentalGroup X x →* FundamentalGroup Y y) (f : C(X, Y)) :
    FundamentalGroup.IsRealizedBy φ f :=
  ⟨PathConnectedSpace.somePath (f x) y, fun _ => Subsingleton.elim _ _⟩

/-- The bend is a homeomorphism of the hyperbolic line. -/
theorem isHomeomorph_lineMap_bend : IsHomeomorph (lineMap bend) := by
  have hm : StrictMono bend := fun a b hab => by
    unfold bend
    split_ifs with ha hb hb <;> nlinarith
  have hs : Function.Surjective bend := fun y => by
    rcases le_or_gt y 0 with h | h
    · exact ⟨y, by simp [bend, h]⟩
    · exact ⟨y / 3, by rw [bend, if_neg (not_le.2 (div_pos h three_pos))]; field_simp⟩
  exact (lineHomeomorph (hm.orderIsoOfSurjective _ hs).toHomeomorph).isHomeomorph

/-- So is the map that is `x` on one side and `x²` on the other. -/
theorem isHomeomorph_lineMap_squareRight : IsHomeomorph (lineMap squareRight) := by
  have hm : StrictMono squareRight := fun a b hab => by
    unfold squareRight
    split_ifs with ha hb hb <;> nlinarith
  have hs : Function.Surjective squareRight := fun y => by
    rcases le_or_gt y 0 with h | h
    · exact ⟨y, by simp [squareRight, h]⟩
    · exact ⟨√y, by rw [squareRight, if_neg (not_le.2 (Real.sqrt_pos.2 h)), Real.sq_sqrt h.le]⟩
  exact (lineHomeomorph (hm.orderIsoOfSurjective _ hs).toHomeomorph).isHomeomorph

/-- The bend of the hyperbolic line by the factor three is quasiconformal, with dilatation three
at the corner. -/
theorem isQuasiconformal_bend :
    line.IsQuasiconformal line (lineMap bend) ∧
      Quasiconformal.linearDilatation (X := line.Metrized) (Y := line.Metrized) (lineMap bend)
        (linePoint 0) = ENNReal.ofReal 3 :=
  ⟨⟨(isHomeomorph_metrized_iff line line _).2 isHomeomorph_lineMap_bend, 3, fun p =>
      (linearDilatation_line _ p).trans_le (linearDilatation_lineMap_bend_le p)⟩,
    le_antisymm ((linearDilatation_line _ _).trans_le (linearDilatation_lineMap_bend_le _))
      (three_le_linearDilatation_lineMap_bend.trans_eq (linearDilatation_line _ _).symm)⟩

/-- The map of the line that is `x` on one side and `x²` on the other is not quasiconformal. -/
theorem not_isQuasiconformal_squareRight :
    IsHomeomorph (X := line.Metrized) (Y := line.Metrized) (lineMap squareRight) ∧
      ¬ line.IsQuasiconformal line (lineMap squareRight) := by
  refine ⟨(isHomeomorph_metrized_iff line line _).2 isHomeomorph_lineMap_squareRight, ?_⟩
  rintro ⟨-, C, hC⟩
  exact ENNReal.ofReal_ne_top (top_le_iff.1 ((linearDilatation_lineMap_squareRight.symm.trans
    (linearDilatation_line _ _).symm).le.trans (hC (linePoint 0))))

/-- A constant map of the line is not quasiconformal: it is no homeomorphism. -/
theorem not_isQuasiconformal_const :
    ¬ line.IsQuasiconformal line (fun _ : HalfSpaceModel 0 => linePoint 0) := fun h => by
  have e := congrArg logHeight
    (((isHomeomorph_metrized_iff line line _).1 h.1).injective
      (a₁ := linePoint 1) (a₂ := linePoint 0) rfl)
  rw [logHeight_linePoint, logHeight_linePoint] at e
  exact one_ne_zero e

/-- The translation of the line is admissible for the identity, though it moves every point. -/
theorem isAdmissible_shiftLine :
    line.IsIsometryInducingSameIso line (ContinuousMap.id (HalfSpaceModel 0))
      (shiftLine : C(HalfSpaceModel 0, HalfSpaceModel 0)) :=
  ⟨shiftLine.surjective, fun a b =>
      (pathEDist_selfStructure _ _).trans
        ((edist_shiftLine a b).trans (pathEDist_selfStructure a b).symm),
    linePoint 0, linePoint 0, MulEquiv.refl _, isRealizedBy_of_simplyConnected _ _,
    isRealizedBy_of_simplyConnected _ _⟩

/-- The identity is admissible for the stretch by two, which is no isometry. -/
theorem isAdmissible_id_doubleLine :
    line.IsIsometryInducingSameIso line (doubleLine : C(HalfSpaceModel 0, HalfSpaceModel 0))
      (ContinuousMap.id (HalfSpaceModel 0)) :=
  ⟨Function.surjective_id, fun _ _ => rfl, linePoint 0, linePoint 0, MulEquiv.refl _,
    isRealizedBy_of_simplyConnected _ _, isRealizedBy_of_simplyConnected _ _⟩

/-- The stretch by two is not admissible: it does not keep distances. -/
theorem not_isAdmissible_doubleLine :
    ¬ line.IsIsometryInducingSameIso line (ContinuousMap.id (HalfSpaceModel 0))
      (doubleLine : C(HalfSpaceModel 0, HalfSpaceModel 0)) := by
  rintro ⟨-, hd, -⟩
  obtain ⟨p, q, hpq⟩ := exists_edist_doubleLine_ne
  exact hpq
    ((pathEDist_selfStructure _ _).symm.trans ((hd p q).trans (pathEDist_selfStructure p q)))

/-- The shift of the ray into itself keeps distances and is not admissible: it is not onto. -/
theorem not_isAdmissible_rayShift :
    ¬ rayStructure.IsIsometryInducingSameIso rayStructure (ContinuousMap.id ray) rayShift :=
  fun h => not_surjective_rayShift h.1

/-- The reflection of the circle keeps distances and is onto, and is not admissible for the
identity: it inverts the fundamental group. -/
theorem not_isAdmissible_flip :
    ¬ circleStructure.IsIsometryInducingSameIso circleStructure (ContinuousMap.id CircleOne)
      (flip : C(CircleOne, CircleOne)) :=
  fun h => not_exists_isRealizedBy_id_flip h.2.2

end Hyperbolic.AdmissibleMapTests

end
