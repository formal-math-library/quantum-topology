/-
Two coupons in the column of the cylinder over the sphere of a row.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.ActsAs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SphereSpanning
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SubstitutionBeside

/-!
# Exchanging the sphere of a row for that of another

If a morphism from the line of the ends of a row to that of another has a left inverse, the
identity cylinder of the first row, varied in a column to show the two coupons, is split through
the sphere of the second row, and the composite of the two halves acts as the identity.

## Main results

* `Canon.SphereRow.exists_actsAs_identity`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff

namespace Canon.SphereRow

open UnrolledWeightModule DecoratedCobordism DecoratedSurface
open SphereCurves (sphere₂)
open SpherePlane (slopePlace)
open Skein (closedBox columnBox radialPlace couponDiagram abs_radialPlace_lt
  strictMono_radialPlace)
open Manifold.RadialCollar (direction coe_direction)
open ModifiedStrand (mirror)
open CouponBall (legAxis)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- A morphism with a left inverse between the lines of two rows gives a cobordism between their
spheres with a left inverse up to acting alike. -/
theorem exists_actsAs_identity (R R' : SphereRow r)
    (hplace : ∀ j, R.place j = legAxis R.ends.length j)
    (hplace' : ∀ j, R'.place j = legAxis R'.ends.length j)
    (hdeg : ∀ j g, weightDegree g (R.ends.get j).1 → g = R.degree j)
    (hdeg' : ∀ j g, weightDegree g (R'.ends.get j).1 → g = R'.degree j)
    (hproj : ∃ e ∈ R.ends, Projective e.1)
    (p : endsObject id R.ends ⟶ endsObject id R'.ends)
    (q : endsObject id R'.ends ⟶ endsObject id R.ends) (hpq : p ≫ q = 𝟙 _) :
    ∃ (A : DecoratedCobordism R.sphere R'.sphere) (G : DecoratedCobordism R'.sphere R.sphere),
      ¬ 4 ∣ r → ∀ P : StatePairing r, IsStatePairing P → ∀ K, IsComposite A G K →
        ActsAs P 1 K R.sphere.identityCylinder := by
  classical
  obtain ⟨-, -, N, φ₁, φ₂, e, hcut, -, hNo, hNi, -, he⟩ :=
    exists_isSphereCut_identityCylinder (isRayShift_refl hplace) hproj 0 0
  have hx : ∀ n (j : Fin n), |20 * radialPlace n j| < 1 := fun n j => by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    linarith [abs_radialPlace_lt _ j]
  obtain ⟨χ, hχ, hχe, -, P₀, hP₀⟩ := hcut.exists_columnChart (c := 1 / 20) ⟨by norm_num, le_rfl⟩
    (x' := fun j => 20 * radialPlace R.ends.length j) (fun j => by ring) (hx _) (δ := 1 / 10)
    ⟨by norm_num, le_rfl⟩
  have hbox : IsClosed (χ '' closedBox) :=
    (Skein.RibbonTangle.isCompact_closedBox.image hχ.1.continuous).isClosed
  obtain ⟨cI, cO, hc, dI, dO, hd, hcut', hdI, hdO, hMo₀, hMi₀, -, -⟩ :=
    hcut.exists_collars_avoiding hbox (disjoint_left.2 <| by
      rintro _ ⟨z, -, rfl⟩
      exact IsCubeFamily.notMem_boundary (W := R.sphere.identityCylinder) hχ z)
  set M₀ := R.sphere.identityCylinder.withCollars hc
  replace hMo₀ := hMo₀ R.sphere.hasAdaptedCollar_identityCylinder
  replace hMi₀ := hMi₀ R.sphere.hasAdaptedInCollar_identityCylinder
  have hM₀ : R.sphere.identityCylinder.IsDiffeomorphic M₀ :=
    R.sphere.identityCylinder.isDiffeomorphic_withCollars hc
  have hpt : ∀ z ∈ columnBox (-(1 + 1 / 10)) (1 + 1 / 10),
      Subtype.val ((χ z).1 : UnitSphere 2) = ‖capColumn (1 / 20) z‖⁻¹ • spaceUpturn
          !₂[capColumn (1 / 20) z 0, -(capColumn (1 / 20) z 1), capColumn (1 / 20) z 2] ∧
      ((χ z).2 : ℝ) = 4 / (‖capColumn (1 / 20) z‖ ^ 2 + 4) := fun z hz => by
    have h2 := (norm_capColumn_mem (c := 1 / 20) ⟨by norm_num, le_rfl⟩
      (Skein.columnBox_subset (by norm_num) (by norm_num) hz)).1
    obtain ⟨⟨h1, h4⟩, -⟩ := he _ (show 1 / 2 ≤ ‖capColumn (1 / 20) z‖ ^ 2 by nlinarith)
    rw [hχe z hz, h1]
    refine ⟨?_, h4⟩
    have hne : mirror (capColumn (1 / 20) z) ≠ 0 :=
      norm_pos_iff.1 (by rw [norm_mirror]; linarith)
    show (sphereUpturn (direction (mirror (capColumn (1 / 20) z))) : E3) = _
    rw [coe_sphereUpturn, coe_direction hne, map_smul, norm_mirror]
    congr 2
  let deg : UnrolledWeightModule r → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) := fun X =>
    Classical.epsilon fun g => weightDegree g X
  have hget : ∀ j, deg (R.ends.get j).1 = R.degree j := fun j => hdeg j _
    (Classical.epsilon_spec (p := fun g => weightDegree g (R.ends.get j).1)
      ⟨_, R.weightDegree_degree j⟩)
  have hget' : ∀ j, deg (R'.ends.get j).1 = R'.degree j := fun j => hdeg' j _
    (Classical.epsilon_spec (p := fun g => weightDegree g (R'.ends.get j).1)
      ⟨_, R'.weightDegree_degree j⟩)
  have hsum : ∀ {S : SphereRow r}, (∀ j, deg (S.ends.get j).1 = S.degree j) →
      (S.ends.map fun e => if e.2 then deg e.1 else -deg e.1).sum = 0 := fun {S} h => by
    conv_lhs => rw [← List.ofFn_get S.ends]
    rw [List.map_ofFn, List.sum_ofFn]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) S.sum_signedDegree
    simp only [Function.comp_apply, h]
  have hw : ∀ {S : SphereRow r}, (∀ j, deg (S.ends.get j).1 = S.degree j) →
      ∀ e ∈ S.ends, weightDegree (deg e.1) e.1 := fun {S} h e he => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 he
    rw [h j]
    exact S.weightDegree_degree j
  obtain ⟨M, ψ, P, μ, hvar, hshow, hμ, hμ', hslab, hMo, hMi⟩ :=
    M₀.exists_isVariation_slab hχ (δ := 1 / 10) (by norm_num) hP₀
      (let ⟨a, ha, hp⟩ := hproj; ⟨a, List.mem_append_left _ ha, hp⟩)
      (couponDiagram p) (couponDiagram q) (y := fun j => 20 * radialPlace R'.ends.length j)
      ((strictMono_radialPlace _).const_mul (by norm_num)) (hx _) deg
      (fun e he g hg => by
        obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ((List.mem_append.1 he).elim id id)
        rw [hdeg j g hg, hget j])
      (fun c hc e he => by
        simp only [couponDiagram, SlicedTangle.slices_comp, List.singleton_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> rcases List.mem_append.1 he with he | he
        exacts [hw hget _ he, hw hget' _ he, hw hget' _ he, hw hget _ he])
      (fun c hc => by
        simp only [couponDiagram, SlicedTangle.slices_comp, List.singleton_append, List.mem_cons,
          List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        exacts [(hsum hget).trans (hsum hget').symm, (hsum hget').trans (hsum hget).symm])
  replace hMo := hMo hdO hMo₀
  replace hMi := hMi hdI hMi₀
  obtain ⟨hd', hvar'⟩ := hvar.exists_of_withCollars
  have hcol : ∀ z ∈ columnBox (-(1 + 1 / 10)) (1 + 1 / 10),
      ‖capColumn (1 / 20) z‖ = 11 / 5 * ‖RowSplit.columnPoint (1 / 20) z‖ ∧
        spaceUpturn !₂[capColumn (1 / 20) z 0, -(capColumn (1 / 20) z 1), capColumn (1 / 20) z 2] =
          (11 / 5 : ℝ) • RowSplit.columnPoint (1 / 20) z := fun z hz => by
    have h12 : z 1 ≤ 12 := by linarith [hz.2.2.2]
    refine ⟨?_, RowSplit.spaceUpturn_capColumn _ h12⟩
    have := congrArg norm (RowSplit.spaceUpturn_capColumn (1 / 20) h12)
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 11 / 5)] at this
    rw [← this]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hplaces : ∀ {S : SphereRow r}, (∀ j, S.place j = legAxis S.ends.length j) →
      ∀ j, S.place j = slopePlace (1 / 20 * (20 * radialPlace S.ends.length j)) := fun {S} h j => by
    rw [h j, show (1 / 20 : ℝ) * (20 * radialPlace S.ends.length j) =
      radialPlace S.ends.length j by ring]
    rfl
  have hS : RowSplit.IsSlab R R' (M.withCollars hd') ψ χ
      ((couponDiagram p).comp (couponDiagram q)) (1 / 20) (1 / 10) μ
      (fun j => 20 * radialPlace R.ends.length j) (fun j => 20 * radialPlace R.ends.length j)
      (fun j => 20 * radialPlace R'.ends.length j) P :=
    { variation := hvar'
      isOpenEmbedding := hχ.1
      smooth := hχ.2.1
      width := ⟨by norm_num, le_rfl⟩
      delta_pos := by norm_num
      delta_le := by norm_num
      fst_eq := fun z hz => by
        rw [(hpt z hz).1, (hcol z hz).2, (hcol z hz).1, smul_smul, mul_inv,
          mul_comm (11 / 5 : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ (by norm_num), mul_one]
      snd_eq := fun z hz => by
        rw [(hpt z hz).2, (hcol z hz).1, mul_pow]
        norm_num
      mu_pos := hμ
      mu_lt := hμ'
      shows := hshow
      slab := hslab
      abs_lt := hx _
      place_eq := hplaces hplace'
      exists_place := fun m => ⟨_, (hx _ m).le, hplaces hplace m⟩ }
  have hext : ∀ F₁ F₂ : singularHomology 1 ↥R'.pointSetᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
      (∀ i γ, IsPointMeridian sphere₂ R'.pointSet (R'.point i).proj γ →
        F₁ (loopHomologyClass γ) = F₂ (loopHomologyClass γ)) → F₁ = F₂ := fun F₁ F₂ hF => by
    have := subsingleton_singularHomology_sphere₂
    refine singularHomology_hom_ext_pointMeridians (S := sphere₂) (finite_range _) ?_
    rintro _ ⟨i, rfl⟩ γ hγ
    exact hF i γ hγ
  obtain ⟨A, G, -, hg⟩ := (hS.isSplit hdeg' hext).exists_isGluing
  have hAG : IsComposite A G M :=
    (show IsComposite A G (M.withCollars hd') from ⟨_, _, _, isDiffeomorphic_refl _,
      isDiffeomorphic_refl _, isDiffeomorphic_refl _, hg⟩).of_isDiffeomorphic
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _) (M.isDiffeomorphic_withCollars hd').symm
  refine ⟨A, G, fun hr Q hQ K hK B W X X' hX hX' => ?_⟩
  rw [one_smul]
  refine (hQ.vector_eq_of_showsInCube (M₀ := M₀) hr hχ hvar hP₀ hshow (by norm_num)
    (let ⟨a, ha, hp⟩ := hproj; ⟨a, List.mem_append_left _ ha, hp⟩) ?_ hMo₀ hMi₀ hMo hMi hM₀
    (hK.isDiffeomorphic hAG) hX' hX).symm
  rw [SlicedTangle.eval_id, SlicedTangle.eval_comp, Skein.eval_couponDiagram,
    Skein.eval_couponDiagram]
  exact hpq.symm

end Canon.SphereRow

end
