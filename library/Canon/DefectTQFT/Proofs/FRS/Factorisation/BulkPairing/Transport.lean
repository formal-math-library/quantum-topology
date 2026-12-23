/-
The two-point function on the round sphere is the one on every two-point sphere.
-/
import Canon.DefectTQFT.FRS.TwoPoint
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.DoubleSurface
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Rays
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Unique
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SphereIso
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Regluing
import Canon.Lemmas.DefectTQFT.FRS.RoundTwoPoint

/-!
# The round sphere suffices

Two-point spheres with the same fields are isomorphic by the map which keeps the coordinates.
Arc balls over a double have their framings over the multiples of `∂y` at the poles, so the lift
of this map carries rays to rays, correlator to correlator and arc balls to arc balls.  A multiple
of the vector of the balls thus passes from one sphere to every other one.

## Main results

* `DefectTQFT.FRS.TwoPointSphere.eq_smul_fillingVector`: one multiple for all spheres.
* `DefectTQFT.FRS.isBulkPairing_of_sphereDouble`: the round sphere determines the pairing.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB DGGPR Set Filter
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointSphere

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet)

omit [RightRigidCategory C] in
theorem snd_mem_roundSphere {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}
    (hco : IsSphereDoubleCoord T D coord) (s : D.surface.surface.carrier) :
    (coord s).2 ∈ roundSphere := by
  have h : _ ^ 2 + _ ^ 2 + _ ^ 2 = (1 : ℝ) := T.coord_mem (D.incl s).1
  rw [hco s]
  split_ifs
  · exact h
  · show _ ^ 2 + (-_) ^ 2 + _ ^ 2 = (1 : ℝ)
    rw [neg_sq]
    exact h

omit [RightRigidCategory C] in
/-- The coordinates move tangentially to the sphere. -/
theorem dot_rate {x : T.sheet.carrier} (v : TangentSpace (𝓡∂ 2) x) :
    (T.coord x).1 * (T.rate v).1 + (T.coord x).2.1 * (T.rate v).2.1 +
      (T.coord x).2.2 * (T.rate v).2.2 = 0 := by
  let F : ℝ × ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
  have hF : HasFDerivAt F _ (T.coord x) :=
    ((((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).pow 2).add
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).pow
        2)).add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt).pow 2)
  have h := mfderiv_comp_apply x hF.differentiableAt.mdifferentiableAt
    (T.coord_smooth.mdifferentiableAt (by simp)) v
  rw [show F ∘ T.coord = fun _ => (1 : ℝ) from funext T.coord_mem, mfderiv_const,
    mfderiv_eq_fderiv, hF.fderiv] at h
  have h' : (2 • (T.coord x).1 ^ (2 - 1)) * (T.rate v).1 +
      (2 • (T.coord x).2.1 ^ (2 - 1)) * (T.rate v).2.1 +
      (2 • (T.coord x).2.2 ^ (2 - 1)) * (T.rate v).2.2 = 0 := h.symm
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat] at h'
  linarith

variable {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)} {colour : Fin 2 → Bool → C}
  {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty D.surface}

/-- **Arc balls determine the framings above the poles**: they lie over positive multiples of
`∂y`. -/
theorem upper_vec (hco : IsSphereDoubleCoord T D coord) (hB : IsArcBalls coord colour coupon B)
    {q : MarkedPoint C D.surface.surface} (hq : q ∈ D.surface.marks)
    (hpos : 0 < (D.incl q.pt).2) :
    ∃ d > (0 : ℝ),
      T.rate (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) q.pt q.vec) = (0, d, 0) := by
  set P : D.surface.surface.carrier → T.sheet.carrier := fun y => (D.incl y).1
  have hP : MDifferentiableAt (𝓡 2) (𝓡∂ 2) P q.pt :=
    (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
  have hev : (fun s => (coord s).2) =ᶠ[𝓝 q.pt] T.coord ∘ P := by
    filter_upwards [(isOpen_lt continuous_const D.incl.continuous.snd).mem_nhds hpos] with s hs
    rw [hco s, if_pos hs]
    rfl
  set w : ℝ × ℝ × ℝ := T.rate (mfderiv (𝓡 2) (𝓡∂ 2) P q.pt q.vec)
  have hchain : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s => (coord s).2) q.pt q.vec : ℝ × ℝ × ℝ)
      = w := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp_apply q.pt (T.coord_smooth.mdifferentiableAt (by simp)) hP q.vec
  obtain ⟨-, hx, hy⟩ := ArcBall.coord_mark_and_vec hB hq
  rw [hchain] at hx hy
  -- the third component vanishes at a pole
  have hz : w.2.2 = 0 := by
    have hb : P q.pt ∈ range T.sheet.bulkPt := by
      refine (D.marks_over q hq).resolve_right ?_
      rintro ⟨b, -⟩
      exact T.isEmpty_bdry.false b
    obtain ⟨b, hb⟩ := hb
    obtain ⟨b, rfl⟩ := T.bulkEquiv.surjective b
    have h := T.dot_rate (mfderiv (𝓡 2) (𝓡∂ 2) P q.pt q.vec)
    rw [show T.coord (P q.pt) = pole b from hb ▸ (T.bulk_pole b).1] at h
    change _ * w.1 + _ * w.2.1 + _ * w.2.2 = 0 at h
    cases b <;> simpa [pole] using h
  have hne : w.2.1 ≠ 0 := fun h0 => by
    obtain ⟨L, hL, -⟩ := D.upper_orientation q.pt hpos
    refine q.vec_ne_zero (L.injective ((hL q.vec).trans ?_ |>.trans (map_zero L).symm))
    exact T.eq_zero_of_rate (Prod.ext hx (Prod.ext h0 hz))
  exact ⟨w.2.1, hy.lt_of_ne hne.symm, Prod.ext hx (Prod.ext rfl hz)⟩

end

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {i j i' j' : C}
  {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'} {T T' : TwoPointSphere A i j i' j' φ φ'}
  {D : Double T.sheet} {D' : Double T'.sheet}
  {coord : D.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)}
  {coord' : D'.surface.surface.carrier → Fin 2 × (ℝ × ℝ × ℝ)} {colour : Fin 2 → Bool → C}
  {coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ}
  {B : DecoratedCobordism DecoratedSurface.empty D.surface}
  {B' : DecoratedCobordism DecoratedSurface.empty D'.surface}

/-- **One multiple for all two-point spheres**: if the correlator is `c` times the vector of arc
balls on one sphere, it is so on every sphere with the same fields. -/
theorem eq_smul_fillingVector (Z : RTTheory k θ d) (hco : IsSphereDoubleCoord T D coord)
    (hco' : IsSphereDoubleCoord T' D' coord') (hB : IsArcBalls coord colour coupon B)
    (hB' : IsArcBalls coord' colour coupon B') (huniq : ∃! y, IsCorrelator Z D' y)
    {x : Z.obj D.surface} {y : Z.obj D'.surface} (hx : IsCorrelator Z D x)
    (hy : IsCorrelator Z D' y) {c : k} (e : x = c • fillingVector Z.map Z.unit B) :
    y = c • fillingVector Z.map Z.unit B' := by
  obtain ⟨f, hf⟩ := exists_iso T T'
  obtain ⟨g, hg, -⟩ := Double.existsUnique_isLift D D' f
  obtain ⟨r, hr, -, happ, -⟩ := hg.exists_incl_apply
  -- the coordinates
  have hc : ∀ s, coord (g.symm s) = coord' s := fun s => by
    obtain ⟨t, rfl⟩ : ∃ t, g t = s := ⟨g.symm s, g.apply_symm_apply s⟩
    rw [g.symm_apply_apply, hco t, hco' (g t), happ]
    simp only [hf, mul_pos_iff_of_pos_left (hr _)]
  -- the rays
  have hrays : MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks)
      D'.surface.marks := by
    refine Double.sameRays_of_upper hg fun b m hm q hq _ hpos hqm => ?_
    have hpos' : 0 < (D'.incl q.pt).2 := by
      rw [hqm, happ]
      exact mul_pos (hr _) hpos
    obtain ⟨a, ha, hav⟩ := T.upper_vec D hco hB hm hpos
    obtain ⟨a', ha', hav'⟩ := T'.upper_vec D' hco' hB' hq hpos'
    refine ⟨a / a', div_pos ha ha', ?_⟩
    have key : ∀ z, z = f.toDiffeomorph (D.incl m.pt).1 → ∀ u : TangentSpace (𝓡∂ 2) z,
        T'.rate u = (0, a', 0) →
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl m.pt).1
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) : EuclideanSpace ℝ (Fin 2)) =
            (a / a') • (u : EuclideanSpace ℝ (Fin 2)) := by
      rintro _ rfl u hu
      refine T'.injective_mfderiv_coord _ ((rate_mfderiv hf _).trans (hav.trans ?_))
      refine Eq.trans ?_ (T'.rate_smul (a / a') u).symm
      rw [hu]
      simp [ha'.ne']
    exact key _ ((congrArg (fun s => (D'.incl s).1) hqm).trans (hg.2 m.pt)) _ hav'
  -- the operator
  obtain ⟨M, hM, hxy⟩ := exists_operator_eq Z.isGraphTQFT.1 hg hrays huniq hx hy
  have hg' := hg.preserves
  have hL := Double.comap_lagrangian hg
  have h1 : (Z.map M).hom (fillingVector Z.map Z.unit B) = fillingVector Z.map Z.unit B' := by
    rw [← ArcBall.fillingVector_eq_of_isArcBalls Z (T'.snd_mem_roundSphere D' hco')
      (ArcBall.isArcBalls_readRays hB hg' hL hrays hc) hB']
    simp only [fillingVector,
      MappingCylinder.map_readRays_relabelOut hg' hL hrays Z.isGraphTQFT.1 B hM]
    rfl
  rw [← hxy, e, ← h1]
  exact map_smul _ c _

end

end DefectTQFT.FRS.TwoPointSphere

namespace DefectTQFT.FRS

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] {A : C} [MonObj A] {i j i' j' : C} (φ : bulkFields k A i j)
  (φ' : bulkFields k A i' j')

/-- The two fields, `φ` at the north pole. -/
def poleFields : ∀ b : Bool, ((bif b then i else i') ⊗ A) ⊗ (bif b then j else j') ⟶ A
  | true => φ.1
  | false => φ'.1

theorem poleFields_mem (b : Bool) :
    poleFields φ φ' b ∈ bulkFields k A (bif b then i else i') (bif b then j else j') := by
  cases b
  exacts [φ'.2, φ.2]

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {i j i' j' : C}

/-- **The round sphere suffices.** -/
theorem isBulkPairing_of_sphereDouble (Z : RTTheory k θ d)
    (huniq : ∀ (W : WorldSheet k A) (D : Double W), ∃! x, IsCorrelator Z D x)
    (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ)
    (P : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k)
    (hround : let colour : Fin 2 → Bool → C :=
        ![fun b => bif b then i else i', fun b => bif b then j else j']
      let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun
        | 0 => e.hom
        | 1 => e'.hom
      ∀ φ φ',
        ∃ (v : Z.obj (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface)
          (B : DecoratedCobordism DecoratedSurface.empty
            (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface),
          IsCorrelator Z (sphereDouble (poleFields φ φ') (poleFields_mem φ φ')) v ∧
            IsArcBalls (Sum.elim (fun q => ((0 : Fin 2), spacePoint q))
              fun q => (1, spacePoint q)) colour coupon B ∧
            fillingVector Z.map Z.unit B ≠ 0 ∧ v = P φ φ' • fillingVector Z.map Z.unit B) :
    IsBulkPairing Z e e' P := by
  intro φ φ'
  obtain ⟨v, B, hv, hB, hne, hvP⟩ := hround φ φ'
  have hco := isSphereDoubleCoord_sphereTwoPoint (poleFields φ φ') (poleFields_mem φ φ')
  refine ⟨⟨(sphereDouble (poleFields φ φ') (poleFields_mem φ φ')).surface, v,
    fillingVector Z.map Z.unit B,
    ⟨sphereTwoPoint (poleFields φ φ') (poleFields_mem φ φ'), _, v, _, B, hv, hco, hB, rfl⟩,
    hne⟩, ?_⟩
  rintro S y z ⟨T, D, y', coord, B', hy, hco', hB', hS⟩
  cases hS
  exact TwoPointSphere.eq_smul_fillingVector (T := sphereTwoPoint (poleFields φ φ')
    (poleFields_mem φ φ')) Z hco hco' hB hB' (huniq _ D) hv hy hvP

end DefectTQFT.FRS

end
