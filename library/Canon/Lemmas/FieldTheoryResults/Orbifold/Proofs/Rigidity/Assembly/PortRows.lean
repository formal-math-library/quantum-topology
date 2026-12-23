/-
The ports of a coupon of a graph with the legs of a dual graph, and rows through them.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.Legs
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.WindowLeg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Shown
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Germs.Ports
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.RowMap

/-!
# The ports of a coupon

At the coupon of a tetrahedron the places are the four faces of the tetrahedron, each with the
base of its ribbon counted from the coupon.  The rows of the square can be run anew so that the
ports of the model go to the feet of the legs and their paths are tangent to them.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_placeEquiv`: the places at the coupon of a tetrahedron.
* `FieldTheoryResults.Orbifold.Rigidity.exists_portRows`: rows through the feet with the tangents of the
  legs.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open LatticeConjectures.Skein (IsSpaceChart)

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {F F' : BordismB.ClosedOrientedManifold 2} {X : BordismB F F'} {τ : OrderedTriangulation F}
  {τ' : OrderedTriangulation F'} {t : BordismTriangulation X τ τ'}
  {G : CobordismGraph (S := R) (S' := R') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- A parameter counted from a coupon is the parameter before the end there. -/
theorem legParam_eq_before (a : Fin (orbifoldSystem t).card × Fin 4) (l : ℝ) :
    legParam G ribbonAt a l = Germs.before
      (G.diagram.graph.dir (legRibbon G ribbonAt a) == !(orbifoldSystem t).outgoing a) l :=
  (Germs.before_eq _ _).symm

/-- **The places at the coupon of a tetrahedron are its faces.** -/
theorem exists_placeEquiv (hG : HasDualLegs G ribbonAt couponAt)
    (a : Fin (orbifoldSystem t).card) :
    ∃ e : Fin 4 ≃ Germs.Place G.diagram.graph (couponAt.symm (orbifoldTet t a)),
      ∀ j, (e j).1 = (orbifoldSystem t).outgoing (a, j) ∧
        Germs.legAt (e j) = (legRibbon G ribbonAt (a, j),
          G.diagram.graph.dir (legRibbon G ribbonAt (a, j)) ==
            !(orbifoldSystem t).outgoing (a, j)) ∧
        ∀ l, Germs.before (Germs.legAt (e j)).2 l = legParam G ribbonAt (a, j) l := by
  have hc : couponAt (couponAt.symm (orbifoldTet t a)) = orbifoldTet t a :=
    couponAt.apply_symm_apply _
  choose f hf₁ hf₂ using fun j : Fin 4 => Germs.exists_legAt (mem_legs_of_face hG (a := (a, j)) hc)
  have hinj : Function.Injective f := fun j j' h => by
    have e := congrArg (fun p => (Germs.legAt p).1) h
    simp only [hf₂] at e
    obtain e' | e' := (triangle_eq_iff _ _).1 (ribbonAt.symm.injective e)
    · exact congrArg Prod.snd e'
    · exact absurd rfl ((mate_orbifoldSystem t _ _).1 e').1
  refine ⟨Equiv.ofBijective f ⟨hinj, fun p => ?_⟩, fun j => ⟨hf₁ j, hf₂ j, fun l => ?_⟩⟩
  · have hp := Germs.legAt_mem p
    rw [legs_eq hG hc, List.mem_map] at hp
    obtain ⟨i, -, hi⟩ := hp
    refine ⟨(orbifoldSystem t).port a p.1 i, Germs.legAt_injective ?_⟩
    rw [hf₂, TetraSystem.outgoing_port]
    exact hi
  · show Germs.before (Germs.legAt (f j)).2 l = _
    rw [hf₂, legParam_eq_before]
    rfl

/-- The index of a leg at its base of the coupon. -/
def legIndex (j : Fin 4) : Fin 2 :=
  ![1, 0, 0, 1] j

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg with its index at the base of its side is the port there. -/
theorem port_legIndex (a : Fin (orbifoldSystem t).card) (j : Fin 4) :
    (orbifoldSystem t).port a ((orbifoldSystem t).outgoing (a, j)) (legIndex j) = j := by
  cases hp : (orbifoldSystem t).positive a <;> fin_cases j <;>
    simp [TetraSystem.port, TetraSystem.outgoing, hp, isUpper, legIndex]

/-- **Rows through the feet of the legs of a coupon, tangent to the legs**, when a chart shows
the coupon as the square in the plane. -/
theorem exists_portRows (hG : HasDualLegs G ribbonAt couponAt) (hn : G.nhd.Nonempty)
    (a : Fin (orbifoldSystem t).card) {χ : ℝ × ℝ × ℝ → W.carrier} {O : Set (ℝ × ℝ × ℝ)}
    (hχ : IsSpaceChart W.orientation χ O) (hO : ∀ q ∈ unitSquare, (q.1, q.2, (0 : ℝ)) ∈ O)
    (hpl : ∀ q ∈ unitSquare,
      G.chart hn (G.diagram.plaque (couponAt.symm (orbifoldTet t a)) q) = χ (q.1, q.2, 0)) :
    ∃ h : ℝ × ℝ → ℝ, IsRowMap h ∧
      (∀ b ∈ Icc (0 : ℝ) 1, h (0, b) = 0 ∧ h (1, b) = 1) ∧
      ∀ j : Fin 4, h (portPoint j) ∈ Icc (0 : ℝ) 1 ∧
        G.chart hn (G.diagram.strand (legRibbon G ribbonAt (a, j))
            (legParam G ribbonAt (a, j) 0)) =
          χ (targetPath h ((orbifoldSystem t).positive a) j
              (level ((orbifoldSystem t).outgoing (a, j))),
            level ((orbifoldSystem t).outgoing (a, j)), 0) ∧
        ∃ b > (0 : ℝ), (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn)
            (G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0))
            (deriv (fun l => G.diagram.strand (legRibbon G ribbonAt (a, j))
              (legParam G ribbonAt (a, j) l)) 0) : EuclideanSpace ℝ (Fin (2 + 1))) =
          b • (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ
            (targetPath h ((orbifoldSystem t).positive a) j
                (level ((orbifoldSystem t).outgoing (a, j))),
              level ((orbifoldSystem t).outgoing (a, j)), 0)
            (outward ((orbifoldSystem t).outgoing (a, j)) *
                deriv (targetPath h ((orbifoldSystem t).positive a) j)
                  (level ((orbifoldSystem t).outgoing (a, j))),
              outward ((orbifoldSystem t).outgoing (a, j)), (0 : ℝ)) :
                EuclideanSpace ℝ (Fin (2 + 1))) := by
  set c := couponAt.symm (orbifoldTet t a) with hcdef
  set pos := (orbifoldSystem t).positive a with hpos
  have hc : couponAt c = orbifoldTet t a := couponAt.apply_symm_apply _
  -- the feet of the two legs on a base
  have key : ∀ top, ∃ x : Fin 2 → ℝ, x 0 < x 1 ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1 ∧
      IsLegAt (G.diagram.strand (legRibbon G ribbonAt (a, (orbifoldSystem t).port a top i)))
        (G.diagram.framing (legRibbon G ribbonAt (a, (orbifoldSystem t).port a top i)))
        (G.diagram.plaque c)
        (G.diagram.graph.dir (legRibbon G ribbonAt (a, (orbifoldSystem t).port a top i)) == !top)
        top (x i) := fun top => by
    obtain ⟨xs, hs, hm, hall⟩ := G.diagram.legs_attached c top
    rw [legs_eq hG hc, List.map_cons, List.map_cons, List.map_nil] at hall
    obtain ⟨x₀, ys, h₀, hall', rfl⟩ := List.forall₂_cons_left_iff.1 hall
    obtain ⟨x₁, ys', h₁, hall'', rfl⟩ := List.forall₂_cons_left_iff.1 hall'
    obtain rfl := List.forall₂_nil_left_iff.1 hall''
    refine ⟨![x₀, x₁], ?_, fun i => ?_⟩
    · simpa using (List.sortedLT_iff_pairwise.1 hs)
    · fin_cases i
      · exact ⟨hm _ (by simp), h₀⟩
      · exact ⟨hm _ (by simp), h₁⟩
  choose x hlt hleg using key
  set o : Fin 4 → Bool := fun j => (orbifoldSystem t).outgoing (a, j) with hodef
  have ho : ∀ j, o j = (pos == isUpper j) := fun j => rfl
  have hj : ∀ j, x (o j) (legIndex j) ∈ Ioo (0 : ℝ) 1 ∧
      IsLegAt (G.diagram.strand (legRibbon G ribbonAt (a, j)))
        (G.diagram.framing (legRibbon G ribbonAt (a, j))) (G.diagram.plaque c)
        (G.diagram.graph.dir (legRibbon G ribbonAt (a, j)) == !o j) (o j)
        (x (o j) (legIndex j)) := fun j => by
    have h := hleg (o j) (legIndex j)
    rwa [show (orbifoldSystem t).port a (o j) (legIndex j) = j from port_legIndex a j] at h
  choose hxI hpt ha hfr using hj
  choose α β hβ htan using ha
  set s : ℝ := if pos then 1 else -1 with hs
  obtain ⟨h, hh, hval, hends⟩ := exists_isRowMap hxI
    (by simpa [ho, isUpper, legIndex] using hlt (o 0))
    (by simpa [ho, isUpper, legIndex] using hlt (o 1))
    (fun j => s * outward (o j) * (α j / β j))
  refine ⟨h, hh, fun b _ => hends b, fun j => ⟨(hval j).1 ▸ Ioo_subset_Icc_self (hxI j), ?_⟩⟩
  have hfl : (if pos then level (o j) else 1 - level (o j)) = level (isUpper j) := by
    rw [ho]
    cases pos <;> cases isUpper j <;> simp [level]
  have hη : targetPath h pos j (level (o j)) = x (o j) (legIndex j) := by
    rw [targetPath, hfl]
    exact (hval j).1
  have hdη : deriv (targetPath h pos j) (level (o j)) = outward (o j) * (α j / β j) := by
    have h1 : HasDerivAt (fun u : ℝ => (port j, if pos then u else 1 - u)) ((0 : ℝ), s)
        (level (o j)) := by
      refine (hasDerivAt_const _ _).prodMk ?_
      rw [hs]
      cases pos
      · simp only [Bool.false_eq_true, if_false]
        exact (hasDerivAt_id' _).const_sub 1
      · simp only [if_true]
        exact hasDerivAt_id' _
    have h2 := (hh.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ h1
    rw [show deriv (targetPath h pos j) (level (o j)) = _ from h2.deriv,
      show ((0 : ℝ), s) = s • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, hfl,
      show (port j, level (isUpper j)) = portPoint j from rfl, (hval j).2]
    simp only [smul_eq_mul, hs]
    cases pos <;> simp
  set q : ℝ × ℝ := (x (o j) (legIndex j), level (o j))
  have hq : q ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self (hxI j), by cases h : o j <;> simp [q, h, level]⟩
  -- the chart read in the drawing
  have hK : IsCompact ((fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) '' unitSquare) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨T, O', hT, hO', hKO', -, -, hTO⟩ := Germs.exists_lift G hn hχ hK
    (by rintro _ ⟨q, hq, rfl⟩; exact hO q hq)
    (by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨_, ⟨G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
        G.diagram.plaque_mem_openCube c q hq⟩, G.diagram.plaque_mem_openCube c q hq⟩, hpl q hq⟩)
  have hTpl : ∀ q ∈ unitSquare, G.diagram.plaque c q = T (q.1, q.2, 0) := fun q hq =>
    G.injOn_chart hn (G.support_subset_nhd ⟨G.diagram.plaque_mem_support c hq,
      G.diagram.plaque_mem_openCube c q hq⟩) (hTO _ (hKO' ⟨q, hq, rfl⟩)).1.1
      ((hpl q hq).trans (hTO _ (hKO' ⟨q, hq, rfl⟩)).2.1.symm)
  have hpt' : G.diagram.strand (legRibbon G ribbonAt (a, j)) (legParam G ribbonAt (a, j) 0) =
      T (q.1, q.2, 0) := by
    rw [legParam_eq_before, Germs.before_zero, ← hTpl q hq]
    exact hpt j
  rw [hη, hdη, hpt', ← mul_assoc, RibbonGraphB.outward_mul_self, one_mul]
  refine ⟨(hTO _ (hKO' ⟨q, hq, rfl⟩)).2.1, β j, hβ j, ?_⟩
  rw [Germs.mfderiv_lift hT hO' (fun x hx => ⟨(hTO x hx).1.1, (hTO x hx).2.1⟩)
    (hKO' ⟨q, hq, rfl⟩)]
  have hd : deriv (fun l => G.diagram.strand (legRibbon G ribbonAt (a, j))
      (legParam G ribbonAt (a, j) l)) 0 =
      β j • fderiv ℝ T (q.1, q.2, 0) (α j / β j, outward (o j), 0) := by
    simp only [legParam_eq_before]
    rw [show deriv (fun l => G.diagram.strand (legRibbon G ribbonAt (a, j))
        (Germs.before (G.diagram.graph.dir (legRibbon G ribbonAt (a, j)) == !o j) l)) 0 = _ from
      (((G.diagram.strand_contDiff _).differentiable (by simp) _).hasDerivAt.scomp (0 : ℝ)
        (Germs.hasDerivAt_before _ 0)).deriv, Germs.before_zero]
    refine (htan j).trans ?_
    rw [Germs.fderiv_plaque_prism hT hTpl hq, Germs.fderiv_plaque_prism hT hTpl hq, ← map_smul,
      ← map_smul, ← map_add, ← map_smul]
    congr 1
    simp [mul_div_cancel₀ _ (hβ j).ne']
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (T (q.1, q.2, 0))) hd).trans
    ((mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart hn) (T (q.1, q.2, 0))).map_smul _ _)

end FieldTheoryResults.Orbifold.Rigidity

end
