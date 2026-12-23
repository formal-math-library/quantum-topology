/-
The marked points of doubles and a lift.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.DefectTQFT.FRS.Transport.Drawing
import Canon.Lemmas.DefectTQFT.FRS.Transport.Labels
import Canon.Lemmas.DefectTQFT.RT.MappingCylinder.Operator
import Canon.Lemmas.DefectTQFT.RT.Rays
import Canon.Lemmas.DefectTQFT.RT.Reframe

/-!
# When a lift carries the rays

The marked points of a double are the points over the insertions.  A lift carries them to the
marked points, and it carries the rays at boundary insertions; it carries all rays as soon as it
carries those above the bulk insertions.

## Main results

* `DefectTQFT.FRS.Double.sameRays_of_upper`: the criterion.
-/

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Double

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X Y : WorldSheet k A} (D : Double X)

/-- A point of the double over `x` lies at the height `±√h`. -/
theorem snd_eq_or (s : D.surface.surface.carrier) :
    (D.incl s).2 = Real.sqrt (D.height (D.incl s).1) ∨
      (D.incl s).2 = -Real.sqrt (D.height (D.incl s).1) := by
  have h : (D.incl s).2 ^ 2 = Real.sqrt (D.height (D.incl s).1) ^ 2 := by
    rw [D.incl_level, Real.sq_sqrt (D.isBoundaryDefining.nonneg _)]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 h

/-- Marked points with the same image in `X × ℝ` are equal. -/
theorem mark_ext {m m' : MarkedPoint C D.surface.surface} (hm : m ∈ D.surface.marks)
    (hm' : m' ∈ D.surface.marks) (h : D.incl m.pt = D.incl m'.pt) : m = m' :=
  D.surface.injOn_pt hm hm' (D.injective_incl h)

/-- The height is positive at a bulk insertion. -/
theorem height_bulkPt_pos (b : X.Bulk) : 0 < D.height (X.bulkPt b) :=
  (D.isBoundaryDefining.nonneg _).lt_of_ne' fun h => by
    have h1 : X.bulkPt b ∈ (𝓡∂ 2).boundary X.carrier := (D.isBoundaryDefining.eq_zero_iff _).1 h
    rw [← (𝓡∂ 2).compl_interior] at h1
    exact h1 (X.bulkPt_interior b)

/-- The height is zero at a boundary insertion. -/
theorem height_bdryPt (b : X.Bdry) : D.height (X.bdryPt b) = 0 :=
  (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)

/-- Off the middle the projection to the world sheet has injective differential. -/
theorem injective_mfderiv_fst {s : D.surface.surface.carrier} (hs : (D.incl s).2 ≠ 0) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s) := by
  rcases lt_or_gt_of_ne hs with h | h
  · obtain ⟨L, hL, -⟩ := D.lower_orientation s h
    exact fun a b e => L.injective ((hL a).trans (e.trans (hL b).symm))
  · obtain ⟨L, hL, -⟩ := D.upper_orientation s h
    exact fun a b e => L.injective ((hL a).trans (e.trans (hL b).symm))

/-- The differential of the embedding, by components. -/
theorem mfderiv_incl_apply (s : D.surface.surface.carrier) (v : TangentSpace (𝓡 2) s) :
    (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s v : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v : EuclideanSpace ℝ (Fin 2)),
        rateAlong (fun y => (D.incl y).2) s v) := by
  have hd : MDifferentiableAt (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s :=
    D.contMDiff_incl.mdifferentiableAt (by simp)
  have h1 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (D.incl s)).comp s
    hd.hasMFDerivAt).mfderiv
  have h2 := ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (D.incl s)).comp s
    hd.hasMFDerivAt).mfderiv
  exact Prod.ext (congrArg (fun L => L v) h1).symm (congrArg (fun L => L v) h2).symm

variable {D} {D' : Double Y} {f : WorldSheet.Iso X Y}
  {g : D.surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ D'.surface.surface.carrier}
  (hg : D.IsLift D' f g)

include hg

/-- The projections commute with the differentials. -/
theorem IsLift.mfderiv_fst_apply (s : D.surface.surface.carrier) (v : TangentSpace (𝓡 2) s) :
    (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g s) (mfderiv (𝓡 2) (𝓡 2) g s v) :
        EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl s).1
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s v) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g s) :=
    (contMDiff_fst.comp D'.contMDiff_incl).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) s :=
    (contMDiff_fst.comp D.contMDiff_incl).mdifferentiableAt (by simp)
  have heq : (fun y => (D'.incl y).1) ∘ g = f.toDiffeomorph ∘ fun y => (D.incl y).1 :=
    funext hg.2
  refine (mfderiv_comp_apply s h1 (g.mdifferentiable (by simp) s) v).symm.trans ?_
  rw [heq]
  exact mfderiv_comp_apply s (f.toDiffeomorph.mdifferentiable (by simp) _) h2 v

/-- A lift keeps the sheets. -/
theorem IsLift.exists_incl_apply :
    ∃ (r : X.carrier → ℝ), (∀ x, 0 < r x) ∧
      (∀ x, Real.sqrt (D'.height (f.toDiffeomorph x)) = r x * Real.sqrt (D.height x)) ∧
      (∀ s, D'.incl (g s) = (f.toDiffeomorph (D.incl s).1, r (D.incl s).1 * (D.incl s).2)) ∧
      ∀ s, (D.incl s).2 = 0 → ∀ v : TangentSpace (𝓡 2) s,
        rateAlong (fun y => (D'.incl y).2) (g s) (mfderiv (𝓡 2) (𝓡 2) g s v) =
          r (D.incl s).1 * rateAlong (fun y => (D.incl y).2) s v := by
  obtain ⟨r, Φ, hr, hΦ, hh, -⟩ := exists_ambient D D' f
  have happ : ∀ s, D'.incl (g s) = Φ (D.incl s) := IsLift.incl_apply hr hΦ hh hg
  refine ⟨r, hr, fun x => ?_, fun s => (happ s).trans (hΦ _), fun s h0 v => ?_⟩
  · rw [hh, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hr x).le]
  set F : AmbientMap f := ⟨r, Φ, hr, hΦ⟩
  have e : (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D'.incl (g s) (mfderiv (𝓡 2) (𝓡 2) g s v) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ
        (D.incl s) (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D.incl s v) := by
    refine (mfderiv_comp_apply s (D'.contMDiff_incl.mdifferentiableAt (by simp))
      (g.mdifferentiable (by simp) s) v).symm.trans ?_
    rw [show D'.incl ∘ g = Φ ∘ D.incl from funext happ]
    exact mfderiv_comp_apply s (Φ.mdifferentiable (by simp) _)
      (D.contMDiff_incl.mdifferentiableAt (by simp)) v
  have h2 := congrArg Prod.snd (((D'.mfderiv_incl_apply _ _).symm.trans e).trans
    ((congrArg _ (D.mfderiv_incl_apply s v)).trans (F.mfderiv_apply _ _)))
  simp only [h0] at h2
  exact h2.trans ((congrArg (r (D.incl s).1 * _ + ·) (zero_mul _)).trans (add_zero _))

omit hg

variable (D) in
/-- The marked points of a double lie over the insertions, as the prescription has them. -/
theorem mark_cases {m : MarkedPoint C D.surface.surface} (hm : m ∈ D.surface.marks) :
    (∃ (b : X.Bulk) (above : Bool), D.incl m.pt =
        (X.bulkPt b, (if above then 1 else -1) * Real.sqrt (D.height (X.bulkPt b))) ∧
      m.positive = false ∧ m.colour = if above then X.bulkLeft b else X.bulkRight b) ∨
    ∃ b, D.incl m.pt = (X.bdryPt b, 0) ∧ m.positive = false ∧ m.colour = X.bdryColour b ∧
      mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec = 0 ∧
      (IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        0 < rateAlong (fun y => (D.incl y).2) m.pt m.vec) ∧
      (¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        rateAlong (fun y => (D.incl y).2) m.pt m.vec < 0) := by
  rcases D.marks_over m hm with ⟨b, hb⟩ | ⟨b, hb⟩
  · left
    obtain ⟨above, habove⟩ : ∃ above : Bool,
        (D.incl m.pt).2 = (if above then 1 else -1) * Real.sqrt (D.height (D.incl m.pt).1) := by
      rcases D.snd_eq_or m.pt with h | h
      · exact ⟨true, by simp [h]⟩
      · exact ⟨false, by simp [h]⟩
    obtain ⟨m', hm', hpt, hpos, hcol, -⟩ := D.marks_bulk b above
    obtain rfl : m = m' := D.mark_ext hm hm'
      (Prod.ext (hb.symm.trans (congrArg Prod.fst hpt).symm)
        (habove.trans (by rw [← hb, hpt])))
    exact ⟨b, above, hpt, hpos, hcol⟩
  · right
    obtain ⟨m', hm', hpt, h⟩ := D.marks_bdry b
    have h0 : (D.incl m.pt).2 = 0 := by
      have := D.incl_level m.pt
      rw [← hb, D.height_bdryPt] at this
      exact sq_eq_zero_iff.1 this
    obtain rfl : m = m' := D.mark_ext hm hm'
      (Prod.ext (hb.symm.trans (congrArg Prod.fst hpt).symm)
        (h0.trans (congrArg Prod.snd hpt).symm))
    exact ⟨b, hpt, h⟩

include hg

/-- **A lift carries rays** as soon as it carries those above the bulk insertions. -/
theorem sameRays_of_upper
    (hup : ∀ b, ∀ m ∈ D.surface.marks, ∀ q ∈ D'.surface.marks, (D.incl m.pt).1 = X.bulkPt b →
      0 < (D.incl m.pt).2 → q.pt = g m.pt → ∃ c > (0 : ℝ),
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl m.pt).1
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) :
            EuclideanSpace ℝ (Fin 2)) =
          c • (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) q.pt q.vec :
            EuclideanSpace ℝ (Fin 2))) :
    MappingCylinder.SameRays (MarkedPoint.map g '' D.surface.marks) D'.surface.marks := by
  obtain ⟨r, hr, hsqrt, happ, hrate⟩ := hg.exists_incl_apply
  -- the marked point over a bulk insertion
  have hbulk : ∀ (m : MarkedPoint C D.surface.surface) b (above : Bool), D.incl m.pt =
      (X.bulkPt b, (if above then 1 else -1) * Real.sqrt (D.height (X.bulkPt b))) →
      ∃ q ∈ D'.surface.marks, q.pt = g m.pt ∧ q.positive = false ∧
        q.colour = if above then X.bulkLeft b else X.bulkRight b := by
    intro m b above hpt
    obtain ⟨q, hq, hqpt, hqpos, hqcol, -⟩ := D'.marks_bulk (f.bulkEquiv b) above
    refine ⟨q, hq, D'.injective_incl ?_, hqpos, ?_⟩
    · rw [hqpt, happ, hpt, ← f.map_bulkPt, hsqrt]
      exact Prod.ext rfl (mul_left_comm _ _ _)
    · rw [hqcol, f.bulkLeft_eq, f.bulkRight_eq]
  have hforw : MappingCylinder.RaysInto (MarkedPoint.map g '' D.surface.marks)
      D'.surface.marks := by
    rintro _ ⟨m, hm, rfl⟩
    rcases D.mark_cases hm with ⟨b, above, hpt, hpos, hcol⟩ |
      ⟨b, hpt, hpos, hcol, hv0, hposv, hnegv⟩
    · obtain ⟨q, hq, hqpt, hqpos, hqcol⟩ := hbulk m b above hpt
      refine ⟨q, hq, hqpt, hqpos.trans hpos.symm, hqcol.trans hcol.symm, ?_⟩
      obtain ⟨qpt, qpos, qvec, qne, qc⟩ := q
      dsimp only at hqpt hqpos hqcol ⊢
      subst hqpt
      have hsqrtpos := Real.sqrt_pos.2 (D.height_bulkPt_pos b)
      have hne : (D'.incl (g m.pt)).2 ≠ 0 := by
        rw [happ, hpt]
        cases above <;> simp [(hr _).ne', hsqrtpos.ne']
      suffices h : ∃ c > (0 : ℝ), (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph (D.incl m.pt).1
          (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D.incl y).1) m.pt m.vec) :
            EuclideanSpace ℝ (Fin 2)) =
          c • (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt) qvec :
            EuclideanSpace ℝ (Fin 2)) by
        obtain ⟨c, hc, e⟩ := h
        refine ⟨c⁻¹, inv_pos.2 hc, D'.injective_mfderiv_fst hne ?_⟩
        refine Eq.trans ?_ ((mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt)).map_smul
          c⁻¹ (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec)).symm
        refine Eq.trans ?_ (congrArg (c⁻¹ • ·) (hg.mfderiv_fst_apply m.pt m.vec)).symm
        exact ((inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e.symm))
      cases above with
      | true =>
        exact hup b m hm _ hq (by rw [hpt]) (by rw [hpt]; simpa using hsqrtpos) rfl
      | false =>
        obtain ⟨m₁, hm₁, hpt₁, -⟩ := D.marks_bulk b true
        obtain ⟨q₁, hq₁, hq₁pt, -⟩ := hbulk m₁ b true (by simpa using hpt₁)
        obtain ⟨c, hc, e⟩ := hup b m₁ hm₁ q₁ hq₁ (by rw [hpt₁])
          (by rw [hpt₁]; simpa using hsqrtpos) hq₁pt
        obtain ⟨a, ha, ea⟩ := D.marks_bulk_opposite b m₁ hm₁ m hm (by rw [hpt₁]) (by rw [hpt])
          (by rw [hpt₁]; simpa using hsqrtpos) (by rw [hpt]; simpa using hsqrtpos)
        obtain ⟨a', ha', ea'⟩ := D'.marks_bulk_opposite (f.bulkEquiv b) q₁ hq₁ _ hq
          (by rw [hq₁pt, happ, hpt₁]; exact f.map_bulkPt b)
          (by show (D'.incl (g m.pt)).1 = _; rw [happ, hpt]; exact f.map_bulkPt b)
          (by rw [hq₁pt, happ, hpt₁]; simpa using mul_pos (hr _) hsqrtpos)
          (by show (D'.incl (g m.pt)).2 < 0; rw [happ, hpt]; simpa using mul_pos (hr _) hsqrtpos)
        refine ⟨a * c / a', div_pos (mul_pos ha hc) ha', ?_⟩
        have hx : (D.incl m.pt).1 = (D.incl m₁.pt).1 := by rw [hpt, hpt₁]
        have key : ∀ (x x' : X.carrier) (u : EuclideanSpace ℝ (Fin 2)) (t : ℝ), x = x' →
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x (t • u) : EuclideanSpace ℝ (Fin 2)) =
              t • (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x' u : EuclideanSpace ℝ (Fin 2)) := by
          rintro x _ u t rfl
          exact (mfderiv (𝓡∂ 2) (𝓡∂ 2) f.toDiffeomorph x).map_smul t u
        have e1 : (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) (g m.pt) qvec :
            EuclideanSpace ℝ (Fin 2)) = -a' •
              (mfderiv (𝓡 2) (𝓡∂ 2) (fun y => (D'.incl y).1) q₁.pt q₁.vec :
                EuclideanSpace ℝ (Fin 2)) := ea'
        refine Eq.trans (congrArg _ ea) ?_
        refine (key _ _ _ _ hx).trans ?_
        rw [e1]
        refine (congrArg ((-a) • ·) e).trans ?_
        have key' : ∀ u : EuclideanSpace ℝ (Fin 2),
            (-a) • c • u = (a * c / a') • (-a') • u := fun u => by
          rw [smul_smul, smul_smul]
          congr 1
          field_simp
        exact key' _
    · obtain ⟨q, hq, hqpt, hqpos, hqcol, hqv0, hqposv, hqnegv⟩ :=
        D'.marks_bdry (f.bdryEquiv b)
      have hqg : q.pt = g m.pt := D'.injective_incl (by
        rw [hqpt, happ, hpt, ← f.map_bdryPt]
        exact Prod.ext rfl (mul_zero _).symm)
      refine ⟨q, hq, hqg, hqpos.trans hpos.symm,
        hqcol.trans ((f.bdryColour_eq b).trans hcol.symm), ?_⟩
      obtain ⟨qpt, qpos, qvec, qne, qc⟩ := q
      dsimp only at hqg hqv0 hqposv hqnegv ⊢
      subst hqg
      set ρ := rateAlong (fun y => (D'.incl y).2) (g m.pt) qvec with hρ
      set ρ₀ := rateAlong (fun y => (D'.incl y).2) (g m.pt) (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec)
        with hρ₀
      have hρ₀' : ρ₀ = r (D.incl m.pt).1 * rateAlong (fun y => (D.incl y).2) m.pt m.vec :=
        hrate m.pt (by rw [hpt]) m.vec
      have hratio : 0 < ρ / ρ₀ := by
        rw [hρ₀']
        by_cases hb : IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
        · exact div_pos (hqposv ((bdryPositive_iff (D' := D') b).2 hb))
            (mul_pos (hr _) (hposv hb))
        · exact div_pos_of_neg_of_neg (hqnegv fun h => hb ((bdryPositive_iff (D' := D') b).1 h))
            (mul_neg_of_pos_of_neg (hr _) (hnegv hb))
      refine ⟨ρ / ρ₀, hratio, D'.injective_mfderiv_incl (g m.pt) ?_⟩
      refine Eq.trans ?_ ((mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) D'.incl (g m.pt)).map_smul
        (ρ / ρ₀) (mfderiv (𝓡 2) (𝓡 2) g m.pt m.vec)).symm
      refine (D'.mfderiv_incl_apply _ _).trans (Eq.trans ?_
        (congrArg ((ρ / ρ₀) • ·) (D'.mfderiv_incl_apply _ _)).symm)
      refine Prod.ext ?_ ?_
      · refine hqv0.trans (((congrArg ((ρ / ρ₀) • ·) ((hg.mfderiv_fst_apply m.pt m.vec).trans
          ((congrArg _ hv0).trans (map_zero _)))).trans (smul_zero _)).symm)
      · exact (div_mul_cancel₀ ρ (fun h => by simp [h] at hratio)).symm
  refine ⟨hforw, fun q hq => ?_⟩
  obtain ⟨m, hm, hmq⟩ : ∃ m ∈ D.surface.marks, g m.pt = q.pt := by
    rcases D'.mark_cases hq with ⟨b, above, hpt, -⟩ | ⟨b, hpt, -⟩
    · obtain ⟨b, rfl⟩ := f.bulkEquiv.surjective b
      obtain ⟨m, hm, hmpt, -⟩ := D.marks_bulk b above
      refine ⟨m, hm, D'.injective_incl ?_⟩
      rw [hpt, happ, hmpt, ← f.map_bulkPt, hsqrt]
      exact Prod.ext rfl (mul_left_comm _ _ _)
    · obtain ⟨b, rfl⟩ := f.bdryEquiv.surjective b
      obtain ⟨m, hm, hmpt, -⟩ := D.marks_bdry b
      refine ⟨m, hm, D'.injective_incl ?_⟩
      rw [hpt, happ, hmpt, ← f.map_bdryPt]
      exact Prod.ext rfl (mul_zero _)
  obtain ⟨q', hq', hq'pt, hq'pos, hq'col, c, hc, hvec⟩ :=
    hforw _ (mem_image_of_mem (MarkedPoint.map g) hm)
  obtain rfl : q' = q := D'.surface.injOn_pt hq' hq (hq'pt.trans hmq)
  exact ⟨_, mem_image_of_mem _ hm, hq'pt.symm, hq'pos.symm, hq'col.symm, c⁻¹, inv_pos.2 hc,
    (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) hvec.symm)⟩

end DefectTQFT.FRS.Double

end
