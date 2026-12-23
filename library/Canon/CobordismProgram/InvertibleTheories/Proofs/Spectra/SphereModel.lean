import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.FreeVertex
import Canon.Lemmas.CobordismProgram.SpectrumMaps.RealisationUnit
import Canon.CobordismProgram.Realization.Proofs.Unit
import Canon.CobordismProgram.SpectrumRealisation

/-!
# Spectra of spaces whose points are iterated suspensions of one point

A sequential spectrum of Hausdorff spaces with two points at the level zero, in which every point
of a higher level is a suspension, and uniquely so off the base point, is the realised free
spectrum on a point.  So the map out of the free spectrum into its singular complex is a weak
equivalence at every level.

## Main results

* `CobordismProgram.FreeSpectrum.isWeakEquivalence_vertexMap_app`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram.FreeSpectrum

open CoherentSpectrumMap

/-- Every simplex of a higher level of the free spectrum at zero is a suspension. -/
theorem exists_σ_eq (q : ℕ) {k : SimplexCategoryᵒᵖ} (y : (level.{0} 0 (q + 1)).obj k) :
    ∃ x e, ((obj.{0} 0).σ q).app k (x, e) = y := by
  obtain ⟨_ | w⟩ := y
  · exact ⟨baseAt (obj.{0} 0) q k, intervalEnd 0 k, σ_base_apply _ q k _⟩
  · refine ⟨cell (Nat.zero_le q) w.1.init, w.1 ⟨q, Nat.zero_le q, q.lt_succ_self⟩, ?_⟩
    rw [σ_cell]
    refine congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext (funext fun i => ?_))
    simp only [Cube.snoc, Cube.init]
    split_ifs with h
    · exact congrArg w.1 (Subtype.ext h.symm)
    · rfl

section

variable {S : SequentialSpectrum.{0}} (c : S.space 0)

/-- The vertex of a point of the level zero. -/
abbrev pointVertex₀ : ((singularSpectrum.obj S).X 0).obj (op ⦋0⦌) :=
  TopCat.toSSetObj₀Equiv.symm c

/-- The realised map out of the free spectrum. -/
def realisedVertexMap (q : ℕ) : C(|(obj.{0} 0).X q|, S.space q) :=
  ((sSetTopAdj.homEquiv _ (TopCat.of (S.space q))).symm
    ((vertexMap (pointVertex₀ c)).app q)).hom

/-- Its values. -/
theorem realisedVertexMap_apply (q : ℕ) {k : SimplexCategory}
    (x : ((obj.{0} 0).X q).obj (op k)) (w : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    realisedVertexMap c q (SSet.toTopSimplexMap x w) =
      TopCat.toSSetObjEquiv _ (op k) (((vertexMap (pointVertex₀ c)).app q).app (op k) x) w :=
  stabilisationBridge.homEquiv_symm_toTopSimplexMap _ x w

/-- The realised map commutes with the suspension of points of simplices. -/
theorem realisedVertexMap_σ (q : ℕ) {k : SimplexCategory} (x : ((obj.{0} 0).X q).obj (op k))
    (e : (Δ[1] : SSet.{0}).obj (op k)) (w : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    realisedVertexMap c (q + 1) (SSet.toTopSimplexMap (((obj.{0} 0).σ q).app (op k) (x, e)) w) =
      S.structMap q (intervalWeight e w, realisedVertexMap c q (SSet.toTopSimplexMap x w)) := by
  rw [realisedVertexMap_apply, realisedVertexMap_apply, hom_σ_apply]
  rfl

/-- The realised map commutes with the structure maps. -/
theorem realisedVertexMap_structMap (q : ℕ) (t : I) (b : |(obj.{0} 0).X q|) :
    realisedVertexMap c (q + 1) ((spectrumRealisation.obj (obj.{0} 0)).structMap q (t, b)) =
      S.structMap q (t, realisedVertexMap c q b) := by
  obtain ⟨k, ⟨x, e⟩, w, h⟩ := SSet.exists_toTopSimplexMap_eq
    ((Realization.prodInterval ((obj.{0} 0).X q)).symm (b, t))
  have h' := congrArg (Realization.prodInterval ((obj.{0} 0).X q)) h
  rw [Homeomorph.apply_symm_apply] at h'
  obtain rfl : SSet.toTopSimplexMap x w = b :=
    (Realization.base_toTopSimplexMap (Y := (obj.{0} 0).X q) (x, e) w).symm.trans
      (congrArg Prod.fst h')
  obtain rfl : intervalWeight e w = t :=
    (Realization.height_toTopSimplexMap (Y := (obj.{0} 0).X q) (x, e) w).symm.trans
      (congrArg Prod.snd h')
  rw [structMap_spectrumRealisation_toTopSimplexMap _ q x e w]
  exact realisedVertexMap_σ c q x e w

/-- The realised map keeps the base point. -/
theorem realisedVertexMap_base (q : ℕ) :
    realisedVertexMap c q (realisedBase (obj.{0} 0) q) = S.base q := by
  rw [realisedBase, realisedVertexMap_apply, hom_base_apply (vertexMap (pointVertex₀ c)) q]
  rfl

/-- At the level zero there are only the base point and the point of the cell. -/
theorem eq_base_or_eq_cell (a : |(obj.{0} 0).X 0|) :
    a = realisedBase (obj.{0} 0) 0 ∨ a = SSet.toTopSimplexMap
      (X := (obj.{0} 0).X 0) (cell le_rfl (Cube.empty 0 (op ⦋0⦌)))
      (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1)) := by
  obtain ⟨k, y, w, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
  let f : k ⟶ ⦋0⦌ := SimplexCategory.const k ⦋0⦌ 0
  obtain ⟨_ | v⟩ := y
  · refine Or.inl ?_
    rw [show (Quot.mk _ none : (level.{0} 0 0).obj (op k)) =
      (level.{0} 0 0).map f.op (Quot.mk _ none) from rfl]
    exact (SSet.toTopSimplexMap_map _ _ _).trans
      (congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))
  · refine Or.inr ?_
    rw [show (Quot.mk _ (some v) : (level.{0} 0 0).obj (op k)) =
      (level.{0} 0 0).map f.op (cell le_rfl (Cube.empty 0 (op ⦋0⦌))) from
      congrArg (fun v => Quot.mk _ (some v)) (Subtype.ext
        ((Cube.eq_empty v.1).trans (Cube.eq_empty _).symm))]
    exact (SSet.toTopSimplexMap_map _ _ _).trans
      (congrArg _ (Subsingleton.elim (α := _root_.stdSimplex ℝ (Fin 1)) _ _))

/-- The realised map sends the point of the cell to the point. -/
theorem realisedVertexMap_cell : realisedVertexMap c 0 (SSet.toTopSimplexMap
    (X := (obj.{0} 0).X 0) (cell le_rfl (Cube.empty 0 (op ⦋0⦌)))
    (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1))) = c := by
  refine (realisedVertexMap_apply c 0 (cell le_rfl (Cube.empty 0 (op ⦋0⦌))) _).trans ?_
  have h : ((vertexMap (pointVertex₀ c)).app 0).app (op ⦋0⦌)
      (cell le_rfl (Cube.empty 0 (op ⦋0⦌))) = pointVertex₀ c := vertexMap_topCell _
  rw [h]
  exact (TopCat.toSSetObj₀Equiv (X := TopCat.of (S.space 0))).apply_symm_apply c

variable (hT : ∀ q, T2Space (S.space q)) (hc : c ≠ S.base 0)
  (h₀ : ∀ z, z = c ∨ z = S.base 0) (hsurj : ∀ q z, ∃ t y, S.structMap q (t, y) = z)
  (hbase : ∀ q t y, S.structMap q (t, y) = S.base (q + 1) → t = 0 ∨ t = 1 ∨ y = S.base q)
  (hinj : ∀ q (t t' : I) y y', S.structMap q (t, y) = S.structMap q (t', y') →
    S.structMap q (t, y) ≠ S.base (q + 1) → t = t' ∧ y = y')

include hc h₀ hsurj hbase hinj in
/-- The realised map is a bijection from a compact space. -/
theorem bijective_realisedVertexMap (q : ℕ) :
    Function.Bijective (realisedVertexMap c q) ∧ CompactSpace |(obj.{0} 0).X q| := by
  let R := spectrumRealisation.obj (obj.{0} 0)
  induction q with
  | zero =>
    refine ⟨⟨fun a a' e => ?_, fun z => ?_⟩, ⟨((Set.toFinite {realisedBase (obj.{0} 0) 0,
      SSet.toTopSimplexMap (X := (obj.{0} 0).X 0) (cell le_rfl (Cube.empty 0 (op ⦋0⦌)))
        (_root_.stdSimplex.vertex (S := ℝ) (0 : Fin 1))}).subset
          fun a _ => eq_base_or_eq_cell a).isCompact⟩⟩
    · rcases eq_base_or_eq_cell a with rfl | rfl <;>
        rcases eq_base_or_eq_cell a' with rfl | rfl
      · rfl
      · exact absurd ((realisedVertexMap_cell c).symm.trans
          (e.symm.trans (realisedVertexMap_base c 0))) hc
      · exact absurd ((realisedVertexMap_cell c).symm.trans
          (e.trans (realisedVertexMap_base c 0))) hc
      · rfl
    · rcases h₀ z with rfl | rfl
      · exact ⟨_, realisedVertexMap_cell _⟩
      · exact ⟨_, realisedVertexMap_base c 0⟩
  | succ q ih =>
    obtain ⟨hb, hK⟩ := ih
    have hrep : ∀ a : |(obj.{0} 0).X (q + 1)|, ∃ (t : I) (b : |(obj.{0} 0).X q|),
        R.structMap q (t, b) = a ∧
          realisedVertexMap c (q + 1) a = S.structMap q (t, realisedVertexMap c q b) := fun a => by
      obtain ⟨k, y, w, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
      obtain ⟨x, e, rfl⟩ := exists_σ_eq q y
      exact ⟨_, _, structMap_spectrumRealisation_toTopSimplexMap _ q x e w,
        realisedVertexMap_σ c q x e w⟩
    have : CompactSpace |(obj.{0} 0).X (q + 1)| := by
      let g : C(I × |(obj.{0} 0).X q|, |(obj.{0} 0).X (q + 1)|) := R.structMap q
      have hg : Function.Surjective g := fun a => by
        obtain ⟨t, b, h, -⟩ := hrep a
        exact ⟨(t, b), h⟩
      exact hg.compactSpace g.continuous
    have hzero : ∀ a : |(obj.{0} 0).X (q + 1)|,
        realisedVertexMap c (q + 1) a = S.base (q + 1) → a = R.base (q + 1) := fun a ha => by
      obtain ⟨t, b, rfl, h⟩ := hrep a
      rcases hbase q t _ (h.symm.trans ha) with rfl | rfl | hy
      · exact R.structMap_zero q b
      · exact R.structMap_one q b
      · rw [show b = R.base q from hb.1 (hy.trans (realisedVertexMap_base c q).symm)]
        exact R.structMap_base q t
    refine ⟨⟨fun a a' e => ?_, fun z => ?_⟩, this⟩
    · by_cases hz : realisedVertexMap c (q + 1) a = S.base (q + 1)
      · exact (hzero a hz).trans (hzero a' (e.symm.trans hz)).symm
      obtain ⟨t, b, rfl, h⟩ := hrep a
      obtain ⟨t', b', rfl, h'⟩ := hrep a'
      obtain ⟨rfl, hy⟩ := hinj q t t' _ _ (h.symm.trans (e.trans h')) fun h₁ => hz (h.trans h₁)
      rw [hb.1 hy]
    · obtain ⟨t, y, rfl⟩ := hsurj q z
      obtain ⟨b, rfl⟩ := hb.2 y
      refine ⟨R.structMap q (t, b), ?_⟩
      exact realisedVertexMap_structMap c q t b

include hT hc h₀ hsurj hbase hinj in
/-- **The singular complex of such a spectrum is freely generated by its point.** -/
theorem isWeakEquivalence_vertexMap_app (q : ℕ) :
    IsWeakEquivalence ((vertexMap (pointVertex₀ c)).app q) := by
  obtain ⟨hb, hK⟩ := bijective_realisedVertexMap c hc h₀ hsurj hbase hinj q
  have := hT q
  let Φ : |(obj.{0} 0).X q| ≃ₜ S.space q :=
    ((realisedVertexMap c q).continuous).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
  let i : |(obj.{0} 0).X q| ≅ TopCat.of (S.space q) :=
    TopCat.isoOfHomeo (X := |(obj.{0} 0).X q|) (Y := TopCat.of (S.space q)) Φ
  have e : sSetTopAdj.homEquiv ((obj.{0} 0).X q) (TopCat.of (S.space q)) i.hom =
      (vertexMap (pointVertex₀ c)).app q :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  rw [← e, Adjunction.homEquiv_unit]
  exact (Realization.isWeakEquivalence_unit _).comp
    (@isWeakEquivalence_of_isIso _ _ (TopCat.toSSet.map i.hom) (Functor.map_isIso _ _))

end

end CobordismProgram.FreeSpectrum
