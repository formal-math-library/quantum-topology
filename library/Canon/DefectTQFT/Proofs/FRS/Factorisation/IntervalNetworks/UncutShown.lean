/-
The network of the uncut sheet shows the straight picture of the edge over the band.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.Recoloured
import Canon.DefectTQFT.Proofs.FRS.Factorisation.IntervalNetworks.ShownStrands
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Moved
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.UncutOff
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Straight
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandleData.SheetLift
import Canon.Lemmas.DefectTQFT.FRS.ModuleNetwork
import Canon.Lemmas.Jordan.Arc

/-!
# The straight picture over the band

In a collar which near a cut interval has the polar lines of its ends, the level of depth `1` meets
the band in two vertical lines.  If a network with the shifted boundary has in the band the three
coupons and the two halves of the edge of the straight picture, and no other coupon or inner
ribbon, its module ribbons fill the rest of these lines, so over the band it shows the straight
picture continued by the lines of the two modules.

## Main definitions

* `DefectTQFT.FRS.endVertex`, `DefectTQFT.FRS.endArm`: the indices at an end.
* `DefectTQFT.FRS.Network.ShowsEdge`: what the network has in the band.

## Main results

* `DefectTQFT.FRS.Network.ShowsEdge.isShownOver`: the figures are shown by the straight picture.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function
open DefectTQFT.FrobeniusNetwork (coaction pairing)
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open CapModel (side_mul_self)

/-- An arc inside another one and sharing an end with it is a piece of it, run in the same
direction. -/
theorem exists_Icc_image_eq_of_subset {X : Type*} [TopologicalSpace X] [T2Space X] {g h : ℝ → X}
    {a b c d : ℝ} (hg : ContinuousOn g (Icc a b)) (hgi : InjOn g (Icc a b)) (hcd : c < d)
    (hh : ContinuousOn h (Icc c d)) (hhi : InjOn h (Icc c d))
    (hsub : h '' Icc c d ⊆ g '' Icc a b) (hab : a ≤ b) (hend : h c = g a ∨ h d = g b) :
    ∃ a' b', a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ g '' Icc a' b' = h '' Icc c d ∧ g a' = h c := by
  set φ : ℝ → ℝ := invFunOn g (Icc a b) ∘ h with hφ
  have hc : ContinuousOn φ (Icc c d) :=
    (Jordan.continuousOn_invFunOn isCompact_Icc hg hgi).comp hh fun t ht =>
      hsub (mem_image_of_mem h ht)
  have hmem : ∀ t ∈ Icc c d, φ t ∈ Icc a b := fun t ht =>
    invFunOn_mem (hsub (mem_image_of_mem h ht))
  have heq : ∀ t ∈ Icc c d, g (φ t) = h t := fun t ht =>
    invFunOn_eq (hsub (mem_image_of_mem h ht))
  have hi : InjOn φ (Icc c d) := fun t ht t' ht' e =>
    hhi ht ht' ((heq t ht).symm.trans ((congrArg g e).trans (heq t' ht')))
  have hl := left_mem_Icc.2 hcd.le
  have hr := right_mem_Icc.2 hcd.le
  have hm : StrictMonoOn φ (Icc c d) := by
    refine (hc.strictMonoOn_of_injOn_Icc' hcd.le hi).resolve_right fun h' => ?_
    have hlt := h' hl hr hcd
    rcases hend with e | e
    · have := hgi (hmem c hl) (left_mem_Icc.2 hab) ((heq c hl).trans e)
      linarith [(hmem d hr).1]
    · have := hgi (hmem d hr) (right_mem_Icc.2 hab) ((heq d hr).trans e)
      linarith [(hmem c hl).2]
  refine ⟨φ c, φ d, (hmem c hl).1, hm hl hr hcd, (hmem d hr).2, ?_, heq c hl⟩
  rw [← hc.image_Icc_of_monotoneOn hcd.le hm.monotoneOn, image_image]
  exact image_congr heq

/-- The vertex at an end in the picture of the edge. -/
def endVertex (σ : Bool) : Fin 3 :=
  if σ then 0 else 1

/-- The half of the edge at an end. -/
def endArm (σ : Bool) : Fin 6 :=
  if σ then 2 else 4

/-- The times of the line of a module at an end in the band of half width `a`, off the vertex. -/
def endTimes (σ : Bool) (a : ℝ) : Set ℝ :=
  {t | |t - side σ / 2| ≤ a ∧ t ∉ Ioo (side σ / 2 - 1 / 40) (side σ / 2 + 1 / 40)}

theorem moduleCurve_fst (σ : Bool) (t : ℝ) :
    (moduleCurve σ t).1 - 1 / 2 = side σ / 4 := by
  cases σ <;> norm_num [moduleCurve, side]

theorem moduleCurve_snd (σ : Bool) (t : ℝ) :
    (moduleCurve σ t).2 - 1 / 2 = side σ * (t - side σ / 2) := by
  cases σ <;> simp [moduleCurve, side]
  all_goals ring

theorem differentiable_moduleCurve (σ : Bool) : Differentiable ℝ (moduleCurve σ) := by
  cases σ
  · exact (differentiable_const (1 / 4 : ℝ)).prodMk differentiable_id.neg
  · exact (differentiable_const (3 / 4 : ℝ)).prodMk differentiable_id

theorem exists_moduleCurve_eq {p : ℝ × ℝ} (h : |p.1 - 1 / 2| = 1 / 4) :
    ∃ σ, ∃ t, p = moduleCurve σ t := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h with h | h
  · exact ⟨true, p.2, Prod.ext (show p.1 = 3 / 4 by linarith) rfl⟩
  · exact ⟨false, -p.2, Prod.ext (show p.1 = 1 / 4 by linarith) (neg_neg p.2).symm⟩

theorem moduleCurve_inj {σ σ' : Bool} {t t' : ℝ} (h : moduleCurve σ t = moduleCurve σ' t') :
    σ = σ' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  cases σ <;> cases σ' <;> simp [moduleCurve] at h1 h2 ⊢ <;> first | exact h2 | norm_num at h1

/-- The middle of a vertex square is on the line of its module. -/
theorem straightSquare_endVertex (σ : Bool) (τ : ℝ) :
    straightSquare (endVertex σ) (2 / 3, τ) =
      moduleCurve σ (side σ / 2 + (2 * τ - 1) / 40) := by
  cases σ <;> simp [endVertex, straightSquare, moduleCurve, side] <;> constructor <;> ring

theorem straightCurve_endArm_zero (σ : Bool) :
    straightCurve (endArm σ) 0 = straightSquare (endVertex σ) (1 / 3, 1) := by
  have hM := isEdgeHeight_edgeTurnHeight.atM
  have hN := isEdgeHeight_edgeTurnHeight.atN
  cases σ <;>
    simp [endArm, endVertex, straightCurve, straightPoint, straightSquare, hM.1, hN.1] <;>
    norm_num

/-- Only the middles of the vertex squares are over the lines of the modules. -/
theorem eq_of_straightSquare_abs {d : Fin 3} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : |(straightSquare d q).1 - 1 / 2| = 1 / 4) :
    (∃ σ, d = endVertex σ) ∧ q.1 = 2 / 3 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := hq
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 h with h | h <;> fin_cases d <;>
    simp [straightSquare] at h ⊢ <;>
    first
      | exact ⟨Or.inl rfl, by linarith⟩
      | exact ⟨Or.inr rfl, by linarith⟩
      | (exfalso; linarith)

theorem injective_straightCurve_endArm (σ : Bool) :
    Function.Injective (straightCurve (endArm σ)) := by
  intro s s' h
  obtain ⟨h1, -⟩ := Prod.ext_iff.1 h
  cases σ <;> simp [endArm, straightCurve, straightPoint] at h1 <;> linarith

theorem deriv_straightCurve_endArm_ne_zero (σ : Bool) (s : ℝ) :
    deriv (straightCurve (endArm σ)) s ≠ 0 := fun h => by
  have hd := ((contDiff_straightCurve (endArm σ)).differentiable (by simp) s).hasDerivAt
  rw [h] at hd
  have h1 : HasDerivAt (fun t => (straightCurve (endArm σ) t).1) 0 s :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := straightCurve (endArm σ) s)).comp_hasDerivAt s hd
  cases σ
  · have h2 : HasDerivAt (fun t => (straightCurve (endArm false) t).1) (17 / 2 * 1 / 40) s :=
      (((hasDerivAt_id' s).const_mul (17 / 2)).const_add 11).div_const 40
    norm_num at h2
    exact absurd (h1.unique h2) (by norm_num)
  · have h2 : HasDerivAt (fun t => (straightCurve (endArm true) t).1) (-(15 / 2 * 1) / 40) s :=
      (((hasDerivAt_id' s).const_mul (15 / 2)).const_sub 28).div_const 40
    norm_num at h2
    exact absurd (h1.unique h2) (by norm_num)

section Lines

variable {C : Type u}

/-- An increasing change of the parameter keeps the oriented lines. -/
theorem curveLines_comp {γ : ℝ → ℝ × ℝ} (hγ : Differentiable ℝ γ) {ψ : ℝ → ℝ}
    (hψ : Differentiable ℝ ψ) (hpos : ∀ s, 0 < deriv ψ s) (Z : C) :
    curveLines (γ ∘ ψ) (Icc 0 1) Z = curveLines γ (Icc (ψ 0) (ψ 1)) Z := by
  have hd : ∀ s, deriv (γ ∘ ψ) s = deriv ψ s • deriv γ (ψ s) := fun s =>
    deriv.scomp s (hγ _) (hψ s)
  have himg : ψ '' Icc 0 1 = Icc (ψ 0) (ψ 1) :=
    hψ.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
      ((strictMono_of_deriv_pos hpos).monotone.monotoneOn _)
  rw [← himg]
  refine Set.ext fun e => ⟨?_, ?_⟩
  · rintro ⟨s, hs, a, ha, rfl⟩
    exact ⟨ψ s, mem_image_of_mem ψ hs, a * deriv ψ s, mul_pos ha (hpos s), by
      rw [hd, smul_smul]; rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, rfl⟩
    exact ⟨s, hs, a / deriv ψ s, div_pos ha (hpos s), by
      rw [hd, smul_smul, div_mul_cancel₀ _ (hpos s).ne']; rfl⟩

/-- The indices of the straight lines of the modules. -/
def endLine (σ top : Bool) : Fin 6 :=
  if σ then if top then 1 else 0 else if top then 5 else 3

/-- The four straight module ribbons are pieces of the lines of the modules. -/
theorem curveLines_endLine (σ top : Bool) (Z : C) :
    curveLines (straightCurve (endLine σ top)) (Icc 0 1) Z = curveLines (moduleCurve σ)
      (if top then Icc (side σ / 2 + 1 / 40) (side σ / 2 + 1 / 2)
        else Icc (side σ / 2 - 1 / 2) (side σ / 2 - 1 / 40)) Z := by
  have key : ∀ ψ : ℝ → ℝ, straightCurve (endLine σ top) = moduleCurve σ ∘ ψ →
      Differentiable ℝ ψ → (∀ s, 0 < deriv ψ s) →
      (Icc (ψ 0) (ψ 1) = if top then Icc (side σ / 2 + 1 / 40) (side σ / 2 + 1 / 2)
        else Icc (side σ / 2 - 1 / 2) (side σ / 2 - 1 / 40)) →
      curveLines (straightCurve (endLine σ top)) (Icc 0 1) Z = _ := fun ψ e h1 h2 h3 => by
    rw [e, curveLines_comp (differentiable_moduleCurve σ) h1 h2, h3]
  have hD := contDiff_straightDepth.differentiable (by simp)
  cases σ <;> cases top
  · refine key (fun s => -(20 + straightDepth s) / 40) ?_ (by fun_prop) (fun s => ?_) ?_
    · funext s
      simp [endLine, straightCurve, straightPoint, moduleCurve]
      constructor <;> ring
    · rw [(((hD s).hasDerivAt.const_add 20).fun_neg.div_const 40).deriv]
      linarith [deriv_straightDepth_neg s]
    · norm_num [straightDepth, side]
  · refine key (fun s => (straightDepth (1 - s) - 20) / 40) ?_ (by fun_prop) (fun s => ?_) ?_
    · funext s
      simp [endLine, straightCurve, straightPoint, moduleCurve]
      constructor <;> ring
    · have h : HasDerivAt (fun s => straightDepth (1 - s))
          (deriv straightDepth (1 - s) * -1) s :=
        (hD (1 - s)).hasDerivAt.comp s ((hasDerivAt_id' s).const_sub 1)
      rw [((h.sub_const 20).div_const 40).deriv]
      linarith [deriv_straightDepth_neg (1 - s)]
    · norm_num [straightDepth, side]
  · refine key (fun s => 19 * s / 40) ?_ (by fun_prop) (fun s => ?_) ?_
    · funext s
      simp [endLine, straightCurve, straightPoint, moduleCurve]
      norm_num
    · rw [(((hasDerivAt_id' s).const_mul 19).div_const 40).deriv]
      norm_num
    · norm_num [side]
  · refine key (fun s => (21 + 19 * s) / 40) ?_ (by fun_prop) (fun s => ?_) ?_
    · funext s
      simp [endLine, straightCurve, straightPoint, moduleCurve]
      norm_num
    · rw [((((hasDerivAt_id' s).const_mul 19).const_add 21).div_const 40).deriv]
      norm_num
    · norm_num [side]

/-- The curves which show the picture: the halves of the edge and the lines of the modules. -/
def bandCurve : Bool ⊕ Bool → ℝ → ℝ × ℝ :=
  Sum.elim (fun σ => straightCurve (endArm σ)) moduleCurve

/-- The times of these curves in the band of half width `a`. -/
def bandTimes (a : ℝ) : Bool ⊕ Bool → Set ℝ :=
  Sum.elim (fun _ => Icc 0 1) fun σ => endTimes σ a

/-- The straight picture and the band lines are the lines of these curves. -/
theorem straightLines_union_bandLines (col : Fin 6 → C) (A₀ M₀ N₀ : C)
    (hcol : col = ![N₀, N₀, A₀, M₀, A₀, M₀]) {a : ℝ} (ha : 1 / 2 ≤ a) :
    (⋃ i, curveLines (straightCurve i) (Icc 0 1) (col i)) ∪ bandLines M₀ N₀ a =
      ⋃ j, curveLines (bandCurve j) (bandTimes a j)
        (Sum.elim (fun _ => A₀) (fun σ => bif σ then N₀ else M₀) j) := by
  subst hcol
  have hunion : ∀ (γ : ℝ → ℝ × ℝ) (I J : Set ℝ) (Z : C),
      curveLines γ (I ∪ J) Z = curveLines γ I Z ∪ curveLines γ J Z := fun γ I J Z =>
    Set.ext fun e => by simp [curveLines, or_and_right, exists_or]
  have hI : ∀ σ, endTimes σ a =
      Icc (side σ / 2 - 1 / 2) (side σ / 2 - 1 / 40) ∪
        Icc (side σ / 2 + 1 / 40) (side σ / 2 + 1 / 2) ∪
        {s | |(moduleCurve σ s).2 - 1 / 2| ≤ a ∧
          ((moduleCurve σ s).2 ≤ 0 ∨ 1 ≤ (moduleCurve σ s).2)} := fun σ => by
    refine Set.ext fun t => ?_
    simp only [endTimes, mem_ofPred_eq, mem_union, mem_Icc, mem_Ioo, abs_le]
    cases σ <;> simp only [moduleCurve, side, Bool.false_eq_true, if_false, if_true] <;>
      grind
  have hline := fun σ top => curveLines_endLine σ top (bif σ then N₀ else M₀)
  have hB : ∀ F : Bool → Set ((ℝ × ℝ) × (ℝ × ℝ) × C), (⋃ b, F b) = F true ∪ F false := fun F =>
    Set.ext fun e => by simp [Bool.exists_bool, or_comm]
  rw [iUnion_sum, hB, hB, bandLines_eq_curveLines, hB]
  simp only [bandCurve, bandTimes, Sum.elim_inl, Sum.elim_inr, hI, hunion, cond_true, cond_false]
  have h0 := hline true false
  have h1 := hline true true
  have h3 := hline false false
  have h5 := hline false true
  simp only [endLine, if_true, if_false, Bool.false_eq_true, cond_true, cond_false]
    at h0 h1 h3 h5
  rw [← h0, ← h1, ← h3, ← h5]
  refine Set.ext fun e => ?_
  simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, endArm, if_true, if_false,
    Bool.false_eq_true]
  simp
  tauto

end Lines

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Network

variable (K : Network X)

/-- Module ribbons of a placed network are in the slice and framed upwards up to their ends. -/
theorem EndsAsModule.slice {K : Network X} {h : X.carrier → ℝ} (hA : K.IsAssembled)
    (hP : K.IsPlacedIn h) {r : Fin K.graph.ribbons} (hr : K.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (K.strand r s).2 = 0 ∧ K.framing r s = (0, 1) := by
  have hleg : ∀ b, ¬ K.IsBoundaryLeg b r := fun b =>
    let ⟨_, _, hget⟩ := hr
    not_isBoundaryLeg_of_mem hget (fun e => absurd e zero_ne_one) b
  refine ⟨(hP.1 r hr.isPlanar).1 s hs, ?_⟩
  have hend : ∀ e, K.framing r (RibbonGraphB.level e) = (0, 1) := fun e => by
    have hfree : ¬ K.graph.IsFree (r, e) := fun hf => by
      rcases ((hA.2.2.2.2.2 r e).1 hf).2 with ⟨p, ab, hv⟩ | ⟨b, hb⟩
      exacts [hr.isPlanar p ab hv, hleg b hb]
    simp only [RibbonGraphB.IsFree, K.annular_eq, true_and, not_forall, not_not] at hfree
    obtain ⟨c, top, hb⟩ := hfree
    obtain ⟨xs, -, -, hf⟩ := K.legs_attached c top
    obtain ⟨i, hi, e'⟩ := List.getElem_of_mem hb
    have := (hf.get hi (hf.length_eq ▸ hi)).2.2
    simpa [e'] using this
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · simpa [RibbonGraphB.level] using hend false
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · simpa [RibbonGraphB.level] using hend true
  exact hP.2.1 r hr.isPlanar (fun b hb => absurd hb (hleg b)) s ⟨h0, h1⟩

/-- What the network of the uncut sheet has in the band `|y| ≤ w` of the interval collar `f`, in
the coordinates `Γ`: the three coupons and the two halves of the edge of the straight picture. -/
structure ShowsEdge (D : Double X) (c : BoundaryCollar X.carrier) (f : ℝ × ℝ → X.carrier) (w : ℝ)
    (Γ : ColumnChart X) : Prop where
  assembled : K.IsAssembled
  placed : K.IsPlacedIn D.height
  shifted : K.IsShiftedBoundary c.depth c.proj
  coupons : ∃ cpn : Fin 3 → Fin K.graph.coupons,
    (∀ d, ∀ q ∈ unitSquare, K.plaque (cpn d) q = Γ (straightSquare d q)) ∧
    (∀ σ, ∃ x, K.kind (cpn (endVertex σ)) = .boundaryVertex x) ∧ K.kind (cpn 2) = .edge ∧
    ∀ d ∉ range cpn, ∀ q ∈ unitSquare, K.plaque d q ∉ f '' closedBand w
  arms : ∃ rA : Bool → Fin K.graph.ribbons,
    (∀ σ, (∀ s ∈ Icc (0 : ℝ) 1, (K.strand (rA σ) s).2 = 0 ∧ K.framing (rA σ) s = (0, 1)) ∧
      (fun s => (K.strand (rA σ) s).1) '' Icc 0 1 =
        (Γ ∘ straightCurve (endArm σ)) '' Icc 0 1 ∧
      (K.strand (rA σ) 0).1 = Γ (straightCurve (endArm σ) 0)) ∧
    ∀ r ∉ range rA, ¬ K.EndsAsModule r →
      ∀ s ∈ Icc (0 : ℝ) 1, (K.strand r s).1 ∉ f '' closedBand w

namespace ShowsEdge

variable {K} {D : Double X} {c : BoundaryCollar X.carrier} {f : ℝ × ℝ → X.carrier}
  {w b : ℝ} {Γ : ColumnChart X} {ρ : ℝ → ℝ} {a₀ φ₁ ε : ℝ} {M N : Mod C A}
  (hK : K.ShowsEdge D c f w Γ) (hc : IsChordCollar f c ρ a₀ φ₁)
  (hf : IsIntervalCollar X f ε M N) (hρ : IsLineRadius ρ) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  (hb : b ∈ Ioc 0 (φ₁ / 100)) (hbw : b / 2 ≤ w) (hw : w ≤ 2 * b)
  (hΓ : ∀ p : ℝ × ℝ, Γ p = f (8 / 5 * (p.1 - 1 / 2), -(b * (p.2 - 1 / 2))))
  (hdom : ∀ p : ℝ × ℝ, (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (b * (p.2 - 1 / 2)) ^ 2 < 1 →
    |b * (p.2 - 1 / 2)| < ε → p ∈ Γ.dom)
  (hins : ∀ β, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → f z ≠ X.bdryPt β)

include hφ₁ hf hb hw in
omit [RightRigidCategory C] in
theorem width_lt : w ≤ φ₁ / 50 ∧ w < ε ∧ φ₁ < 1 :=
  ⟨by linarith [hb.2], by linarith [hb.2, hφ₁.1, hφ₁.2], hφ₁.2.trans hf.width.2⟩

include hb in
theorem abs_band (p : ℝ × ℝ) : |-(b * (p.2 - 1 / 2))| ≤ w ↔ |p.2 - 1 / 2| ≤ w / b := by
  rw [abs_neg, abs_mul, abs_of_pos hb.1, le_div_iff₀ hb.1, mul_comm]

/-- The point of the disc with given coordinates is in the band. -/
def InBand (b w : ℝ) (p : ℝ × ℝ) : Prop :=
  ((8 / 5 * (p.1 - 1 / 2), -(b * (p.2 - 1 / 2))) : ℝ × ℝ) ∈ closedBand w

include hφ₁ hf hb hw in
omit [RightRigidCategory C] in
theorem inBand_of {p : ℝ × ℝ} (h1 : |p.1 - 1 / 2| ≤ 1 / 2) (h2 : |p.2 - 1 / 2| ≤ w / b) :
    InBand b w p ∧ (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (b * (p.2 - 1 / 2)) ^ 2 < 1 ∧
      |b * (p.2 - 1 / 2)| < ε := by
  obtain ⟨hw50, hwε, hφ⟩ := width_lt hf hφ₁ hb hw
  have hy := (abs_band hb p).2 h2
  have hy' : |b * (p.2 - 1 / 2)| ≤ w := by rwa [abs_neg] at hy
  have hx2 : (p.1 - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have hy2 : (b * (p.2 - 1 / 2)) ^ 2 ≤ (1 / 50) ^ 2 := sq_le_sq'
    (by linarith [(abs_le.1 hy').1]) (by linarith [(abs_le.1 hy').2])
  refine ⟨⟨?_, hy⟩, by nlinarith, hy'.trans_lt hwε⟩
  show (8 / 5 * (p.1 - 1 / 2)) ^ 2 + (-(b * (p.2 - 1 / 2))) ^ 2 ≤ 1
  nlinarith

include hφ₁ hf hb hw hbw in
omit [RightRigidCategory C] in
theorem inBand_unitSquare {p : ℝ × ℝ} (hp : p ∈ unitSquare) : InBand b w p :=
  (inBand_of hf hφ₁ hb hw (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    ((abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩ : |p.2 - 1 / 2| ≤ 1 / 2).trans
      (by rw [le_div_iff₀ hb.1]; linarith))).1

include hΓ in
omit [RightRigidCategory C] in
theorem apply_mem {p : ℝ × ℝ} (hp : InBand b w p) : Γ p ∈ f '' closedBand w :=
  hΓ p ▸ mem_image_of_mem f hp

include hΓ hb in
omit [RightRigidCategory C] in
theorem exists_coord {x : X.carrier} (hx : x ∈ f '' closedBand w) :
    ∃ p, InBand b w p ∧ Γ p = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hb0 := hb.1.ne'
  have e : (8 / 5 * ((1 / 2 + 5 / 8 * z.1) - 1 / 2), -(b * ((1 / 2 - z.2 / b) - 1 / 2))) = z :=
    Prod.ext (by ring) (by field_simp; ring)
  exact ⟨(1 / 2 + 5 / 8 * z.1, 1 / 2 - z.2 / b), by rw [InBand, e]; exact hz, by rw [hΓ, e]⟩

include hΓ hφ₁ hf hb hw in
omit [RightRigidCategory C] in
theorem inj {p p' : ℝ × ℝ} (hp : InBand b w p) (hp' : InBand b w p') (h : Γ p = Γ p') :
    p = p' := by
  rw [hΓ, hΓ] at h
  have hε := (width_lt hf hφ₁ hb hw).2.1
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1
    (hf.injOn ⟨hp.1, hp.2.trans_lt hε⟩ ⟨hp'.1, hp'.2.trans_lt hε⟩ h)
  exact Prod.ext (by simpa using e1)
    (by linarith [mul_left_cancel₀ hb.1.ne' (neg_injective e2)])

include hc hρ hΓ hφ₁ hf hb hw in
omit [RightRigidCategory C] in
/-- **The level of depth `1` in the band**: two vertical lines. -/
theorem depth_eq_one_iff {p : ℝ × ℝ} (hp : InBand b w p) :
    c.depth (Γ p) = 1 ↔ |p.1 - 1 / 2| = 1 / 4 := by
  obtain ⟨hw50, -, -⟩ := width_lt hf hφ₁ hb hw
  rcases le_or_gt |p.1 - 1 / 2| (1 / 4) with h | h
  · set z : Net.Plane := !₂[40 * (p.1 - 1 / 2), 40 * (p.2 - 1 / 2)] with hz
    have hz0 : |z 0| = 40 * |p.1 - 1 / 2| := by simp [hz, abs_mul]
    have hz1 : |z 1| ≤ 80 := by
      have := ((abs_band hb p).1 hp.2).trans
        (show w / b ≤ 2 by rwa [div_le_iff₀ hb.1])
      simp [hz, abs_mul]
      linarith
    have he : stripDraw f b true z = Γ p := by
      rw [stripDraw_apply, hΓ]
      simp only [hz, side, if_true]
      refine congrArg f (Prod.ext ?_ ?_) <;> simp <;> ring
    have hd := (hc.depth_stripDraw hρ hφ₁ hf hb true (z := z) (by linarith) hz1).2.1
    rw [he, hz0] at hd
    exact hd.trans ⟨fun e => by linarith, fun e => by linarith⟩
  · obtain ⟨t, ht, m, he, hlt, -, -⟩ := hc.exists_line hρ hφ₁ hf hp.1
      (hp.2.trans (by linarith [hφ₁.1]))
      (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)]; linarith)
    have ht1 : t < 1 := hlt.1 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 5)]
      linarith)
    rw [hΓ, ← he, c.depth_point ht.1 (by linarith)]
    exact ⟨fun e => absurd e ht1.ne, fun e => absurd e h.ne'⟩

include hφ₁ hf hb hw in
omit [RightRigidCategory C] in
theorem inBand_moduleCurve {σ : Bool} {t : ℝ} (ht : |t - side σ / 2| ≤ w / b) :
    InBand b w (moduleCurve σ t) ∧
      (8 / 5 * ((moduleCurve σ t).1 - 1 / 2)) ^ 2 + (b * ((moduleCurve σ t).2 - 1 / 2)) ^ 2 < 1 ∧
      |b * ((moduleCurve σ t).2 - 1 / 2)| < ε := by
  refine inBand_of hf hφ₁ hb hw ?_ ?_
  · rw [moduleCurve_fst]
    cases σ <;> norm_num [side]
  · rwa [moduleCurve_snd, abs_mul, abs_side, one_mul]

include hb in
theorem abs_of_inBand {σ : Bool} {t : ℝ} (h : InBand b w (moduleCurve σ t)) :
    |t - side σ / 2| ≤ w / b := by
  have := (abs_band hb _).1 h.2
  rwa [moduleCurve_snd, abs_mul, abs_side, one_mul] at this

include hc hf hρ hφ₁ hb hw hΓ hins in
omit [RightRigidCategory C] in
/-- The module at a boundary point under the middle of a vertex. -/
theorem segmentLabel_eq {σ : Bool} {x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)}
    {t : ℝ} (ht : |t - side σ / 2| ≤ w / b) (hdomt : moduleCurve σ t ∈ Γ.dom)
    (hx : c.proj (Γ (moduleCurve σ t)) = x.1) : X.segmentLabel x = bif σ then N else M := by
  obtain ⟨hp, -, -⟩ := inBand_moduleCurve hf hφ₁ hb hw ht
  obtain ⟨hw50, -, hφ⟩ := width_lt hf hφ₁ hb hw
  set z : ℝ × ℝ := (8 / 5 * ((moduleCurve σ t).1 - 1 / 2), -(b * ((moduleCurve σ t).2 - 1 / 2)))
  have hz1 : z.1 = side σ * (2 / 5) := by
    show 8 / 5 * ((moduleCurve σ t).1 - 1 / 2) = _
    rw [moduleCurve_fst]
    ring
  have habs : |z.1| = 2 / 5 := by rw [hz1, abs_mul, abs_side]; norm_num
  have hz2 : |z.2| ≤ φ₁ / 50 := hp.2.trans hw50
  obtain ⟨y, hy, hy2, hpush, hbd⟩ := hc.exists_push_eq hρ hφ₁ hf habs.le hz2
  have hyb := hbd.2 habs
  have hxy : x.1 = f y := by
    rw [← hx, hΓ]
    show c.proj (f z) = _
    rw [← hpush, (c.push_boundary hyb).2]
  have hcirc : y.1 ^ 2 + y.2 ^ 2 = 1 :=
    (hf.boundary y ⟨hy, hy2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩).1 hyb
  have hsign : 0 < side σ * y.1 := by
    rcases hc.eq_or_exists_endPolar hf hρ hφ₁ hp.1 (hz2.trans (by linarith [hφ₁.1])) hpush with
      ⟨e, -⟩ | ⟨s, φ, hφm, t', ht', e, ez⟩
    · have hzb : Γ (moduleCurve σ t) ∈ (𝓡∂ 2).boundary X.carrier := by
        rw [hΓ]
        exact (e ▸ hyb : f z ∈ _)
      exact absurd hzb fun h => (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).le_bot
        ⟨Γ.mapsTo_interior hdomt, h⟩
    · have hy' := hf.injOn ⟨hy, hy2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩
        (IsChordCollar.endPolar_mem_strip hρ hφ₁ s ht'.1 hφm) e
      have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hφm.1, Real.pi_gt_three], by linarith [hφm.2, Real.pi_gt_three]⟩
      have hR := (IsChordCollar.radiusAt_mem hρ ht'.1 φ).1
      have hR' := (IsChordCollar.radiusAt_mem hρ
        (zero_le_one.trans (BoundaryCollar.one_le_shift ht'.1)) φ).1
      have e1 : z.1 = side s * (BandProfile.radiusAt (ρ φ) (BoundaryCollar.shift t') *
          Real.cos φ) := congrArg Prod.fst ez
      have e2 : y.1 = side s * (BandProfile.radiusAt (ρ φ) t' * Real.cos φ) :=
        congrArg Prod.fst hy'
      have hpos := mul_pos (show (0 : ℝ) < _ from lt_of_lt_of_le (by norm_num) hR) hcos
      have hpos' := mul_pos (show (0 : ℝ) < _ from lt_of_lt_of_le (by norm_num) hR') hcos
      obtain rfl : s = σ := by
        rw [hz1] at e1
        cases σ <;> cases s <;> simp [side] at e1 ⊢ <;> linarith
      rw [e2, ← mul_assoc, side_mul_self, one_mul]
      exact hpos
  -- along the arc of the circle to the end of the interval
  set g : ℝ → ℝ × ℝ := fun v => (side σ * Real.sqrt (1 - v ^ 2), v) with hg
  have hgd : ∀ v ∈ Icc (-(φ₁ / 8)) (φ₁ / 8), g v ∈ discStrip ε ∧ (g v).1 ^ 2 + (g v).2 ^ 2 = 1 :=
    fun v hv => by
      have hv1 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2, hφ₁.1]
      have h1 : (g v).1 ^ 2 + (g v).2 ^ 2 = 1 := by
        simp only [hg, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 - v ^ 2 by linarith),
          show side σ ^ 2 = 1 by rw [sq]; exact side_mul_self σ]
        ring
      exact ⟨⟨h1.le, (abs_le.2 hv).trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩, h1⟩
  have hgm : ∀ v ∈ Icc (-(φ₁ / 8)) (φ₁ / 8),
      f (g v) ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := fun v hv =>
    ⟨(hf.boundary _ (hgd v hv).1).2 (hgd v hv).2, by
      rintro ⟨β, hβ⟩
      exact hins β _ (hgd v hv).1.1 (abs_le.2 hv) hβ.symm⟩
  have hcg : Continuous g := by simp only [hg]; fun_prop
  have hcont : ContinuousOn (fun v => f (g v)) (Icc (-(φ₁ / 8)) (φ₁ / 8)) :=
    hf.contMDiffOn.continuousOn.comp hcg.continuousOn fun v hv => (hgd v hv).1
  set G : Icc (-(φ₁ / 8)) (φ₁ / 8) → ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt) := fun v =>
    ⟨f (g v), hgm v v.2⟩
  have hGc : Continuous G := hcont.domRestrict.subtype_mk _
  have : PreconnectedSpace (Icc (-(φ₁ / 8)) (φ₁ / 8)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hgy : g y.2 = y := by
    refine Prod.ext ?_ rfl
    show side σ * Real.sqrt (1 - y.2 ^ 2) = y.1
    rw [show 1 - y.2 ^ 2 = (side σ * y.1) ^ 2 by
      rw [mul_pow, sq (side σ), side_mul_self]; linarith, Real.sqrt_sq hsign.le, ← mul_assoc,
      side_mul_self, one_mul]
  have e : X.segmentLabel x = X.segmentLabel (G ⟨0, by linarith [hφ₁.1], by linarith [hφ₁.1]⟩) := by
    rw [show x = G ⟨y.2, abs_le.1 hy2⟩ from Subtype.ext (hxy.trans (congrArg f hgy.symm))]
    exact (X.isLocallyConstant_segmentLabel.comp_continuous hGc).apply_eq_of_preconnectedSpace _ _
  rw [e]
  have h0 : g 0 = (side σ, 0) := by simp [hg]
  cases σ
  · exact hf.left_label _ (by show f (g 0) = _; rw [h0]; simp [side])
  · exact hf.right_label _ (by show f (g 0) = _; rw [h0]; simp [side])

include hK hf hφ₁ hb hw hc hρ hΓ in
/-- A module ribbon in the band is on the lines of the modules, off the open squares. -/
theorem mem_endTimes {r : Fin K.graph.ribbons} (hr : K.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ} (hp : InBand b w p) (he : (K.strand r s).1 = Γ p) :
    ∃ σ, ∃ t ∈ endTimes σ (w / b), p = moduleCurve σ t := by
  have hd := hK.shifted.2.1 r hr s hs
  rw [he, depth_eq_one_iff hc hf hρ hφ₁ hb hw hΓ hp] at hd
  obtain ⟨σ, t, rfl⟩ := exists_moduleCurve_eq hd
  refine ⟨σ, t, ⟨abs_of_inBand hb hp, fun ht => ?_⟩, rfl⟩
  obtain ⟨cpn, hpl, -⟩ := hK.coupons
  have hq : ((2 / 3, 20 * (t - side σ / 2) + 1 / 2) : ℝ × ℝ) ∈ unitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, by linarith [ht.1], by linarith [ht.2]⟩
  have e : K.strand r s =
      (K.plaque (cpn (endVertex σ)) (2 / 3, 20 * (t - side σ / 2) + 1 / 2), 0) :=
    Prod.ext (by rw [hpl _ _ hq, straightSquare_endVertex, he]; congr 2; ring)
      (hr.slice hK.assembled hK.placed hs).1
  obtain ⟨-, top, -, -, h2⟩ := K.strand_plaque r _ s hs _ hq e
  cases top <;> simp [RibbonGraphB.level] at h2 <;> linarith [ht.1, ht.2]

include hK hf hφ₁ hb hbw hw hc hρ hΓ hdom hins in
/-- **A vertex at an end**: its colours, its morphism and where its ribbons are attached. -/
theorem vertex (σ : Bool) {cpn : Fin 3 → Fin K.graph.coupons}
    (hpl : ∀ d, ∀ q ∈ unitSquare, K.plaque (cpn d) q = Γ (straightSquare d q))
    {x : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)}
    (hx : K.kind (cpn (endVertex σ)) = .boundaryVertex x) :
    ∃ m₁ a m₂, K.LegsAre (cpn (endVertex σ)) [m₁] [a, m₂] ∧
      K.colouring.ribbon m₁ = (bif σ then N else M).X ∧ K.colouring.ribbon a = A ∧
      K.colouring.ribbon m₂ = (bif σ then N else M).X ∧
      Arrow.mk (K.colouring.coupon (cpn (endVertex σ))) =
        Arrow.mk (coaction A (bif σ then N else M).X) ∧
      K.EndsAsModule m₁ ∧ K.EndsAsModule m₂ ∧
      (K.strand m₁ 1).1 = Γ (moduleCurve σ (side σ / 2 - 1 / 40)) ∧
      (K.strand m₂ 0).1 = Γ (moduleCurve σ (side σ / 2 + 1 / 40)) := by
  have hcoord : ∀ q ∈ unitSquare, InBand b w (straightSquare (endVertex σ) q) := fun q hq =>
    inBand_unitSquare hf hφ₁ hb hbw hw (straightSquare_mem _ hq)
  have hmid : ∀ q ∈ unitSquare, c.depth (K.plaque (cpn (endVertex σ)) q) = 1 → q.1 = 2 / 3 :=
    fun q hq hd => by
      rw [hpl _ _ hq, depth_eq_one_iff hc hf hρ hφ₁ hb hw hΓ (hcoord q hq)] at hd
      exact (eq_of_straightSquare_abs hq hd).2
  -- the label
  have hlab : X.segmentLabel x = bif σ then N else M := by
    obtain ⟨x₀, hx₀, hcross, hy⟩ := hK.shifted.2.2.1 _ (Or.inl ⟨x, hx⟩)
    obtain ⟨τ, hτ, he⟩ := hy x hx
    have hq : (x₀, τ) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx₀, hτ⟩
    obtain rfl : x₀ = 2 / 3 := hmid _ hq ((hcross _ hq).1.2 rfl)
    rw [hpl _ _ hq, straightSquare_endVertex] at he
    have ht : |side σ / 2 + (2 * τ - 1) / 40 - side σ / 2| ≤ w / b := by
      refine le_trans ?_ (show 1 / 2 ≤ w / b by rw [le_div_iff₀ hb.1]; linarith)
      rw [abs_le]
      constructor <;> linarith [hτ.1, hτ.2]
    obtain ⟨-, h1, h2⟩ := inBand_moduleCurve hf hφ₁ hb hw ht
    exact segmentLabel_eq hc hf hρ hφ₁ hb hw hΓ hins ht (hdom _ h1 h2) he
  obtain ⟨bot, top, hl, hbot, htop, hmor⟩ := hK.assembled.1 (cpn (endVertex σ))
  rw [hx] at hbot htop hmor
  simp only [CouponKind.bottom, List.map_eq_singleton_iff] at hbot
  obtain ⟨m₁, rfl, hm₁⟩ := hbot
  simp only [CouponKind.top, List.map_eq_cons_iff, List.map_eq_nil_iff] at htop
  obtain ⟨a, _, rfl, ha, m₂, _, rfl, hm₂, rfl⟩ := htop
  rw [hlab] at hm₁ hm₂
  have hend₁ : K.EndsAsModule m₁ := ⟨_, Or.inl ⟨x, hx⟩, by simp [hl.1]⟩
  have hend₂ : K.EndsAsModule m₂ := by
    have := hK.assembled.2.2.2.2.1 (cpn (endVertex σ)) 1 m₂ (by simp [hl.2])
    simpa [Network.HasTarget, hx] using this
  refine ⟨m₁, a, m₂, hl, hm₁, ha, hm₂, ?_, hend₁, hend₂, ?_, ?_⟩
  · rw [hmor, CouponKind.morphism]
    exact congrArg (fun L : Mod C A => Arrow.mk (coaction A L.X)) hlab
  · obtain ⟨xs, -, hxs, hatt⟩ := K.legs_attached (cpn (endVertex σ)) false
    rw [hl.1] at hatt
    simp only [List.map_cons, List.map_nil, List.forall₂_cons_left_iff,
      List.forall₂_nil_left_iff] at hatt
    obtain ⟨ξ, _, hat, rfl, rfl⟩ := hatt
    have hξ : ((ξ, 0) : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hxs ξ (by simp)), by simp⟩
    have e : K.strand m₁ 1 = (K.plaque (cpn (endVertex σ)) (ξ, 0), 0) := by
      simpa [RibbonGraphB.level] using hat.1
    have hξ' : ξ = 2 / 3 := hmid _ hξ (by
      have h := hK.shifted.2.1 m₁ hend₁ 1 (right_mem_Icc.2 zero_le_one)
      rwa [e] at h)
    subst hξ'
    rw [e, hpl _ _ hξ, straightSquare_endVertex]
    exact congrArg (fun u => Γ (moduleCurve σ u)) (by ring)
  · obtain ⟨xs, -, hxs, hatt⟩ := K.legs_attached (cpn (endVertex σ)) true
    rw [hl.2] at hatt
    simp only [List.map_cons, List.map_nil, List.forall₂_cons_left_iff,
      List.forall₂_nil_left_iff] at hatt
    obtain ⟨ξ₀, _, -, ⟨ξ, _, hat, rfl, rfl⟩, rfl⟩ := hatt
    have hξ : ((ξ, 1) : ℝ × ℝ) ∈ unitSquare :=
      ⟨Ioo_subset_Icc_self (hxs ξ (by simp)), by simp⟩
    have e : K.strand m₂ 0 = (K.plaque (cpn (endVertex σ)) (ξ, 1), 0) := by
      simpa [RibbonGraphB.level] using hat.1
    have hξ' : ξ = 2 / 3 := hmid _ hξ (by
      have h := hK.shifted.2.1 m₂ hend₂ 0 (left_mem_Icc.2 zero_le_one)
      rwa [e] at h)
    subst hξ'
    rw [e, hpl _ _ hξ, straightSquare_endVertex]
    exact congrArg (fun u => Γ (moduleCurve σ u)) (by ring)

include hK hf hφ₁ hb hbw hw hc hρ hΓ hdom hins in
/-- **The rest of a line**: an interval of it off the vertex, with an end where a module ribbon is
attached, is run through by that ribbon. -/
theorem runsAlong_ray {σ : Bool} {c₀ d₀ : ℝ} (hcd : c₀ < d₀)
    (hmem : Icc c₀ d₀ ⊆ endTimes σ (w / b)) {r : Fin K.graph.ribbons} (hr : K.EndsAsModule r)
    {e : Bool} (hend : (K.strand r (RibbonGraphB.level e)).1 =
      Γ (moduleCurve σ (if e then d₀ else c₀))) :
    ∀ t ∈ Icc c₀ d₀, ∃ s ∈ Icc (0 : ℝ) 1, K.RunsAlong r s Γ (moduleCurve σ) t := by
  obtain ⟨cpn, hpl, hvert, hedge, hother⟩ := hK.coupons
  have hband : ∀ t ∈ Icc c₀ d₀, InBand b w (moduleCurve σ t) ∧ moduleCurve σ t ∈ Γ.dom :=
      fun t ht =>
    let h := inBand_moduleCurve hf hφ₁ hb hw (hmem ht).1
    ⟨h.1, hdom _ h.2.1 h.2.2⟩
  have hγ : ContinuousOn (Γ ∘ moduleCurve σ) (Icc c₀ d₀) :=
    Γ.contMDiffOn.continuousOn.comp (differentiable_moduleCurve σ).continuous.continuousOn
      fun t ht => (hband t ht).2
  have hγi : InjOn (Γ ∘ moduleCurve σ) (Icc c₀ d₀) := fun t ht t' ht' h =>
    (moduleCurve_inj (inj hf hφ₁ hb hw hΓ (hband t ht).1 (hband t' ht').1 h)).2
  let img : Fin K.graph.ribbons → Set X.carrier := fun r' =>
    (fun s => (K.strand r' s).1) '' Icc 0 1
  have hcimg : ∀ r', IsClosed (img r') := fun r' => (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn (K.strand_contMDiffOn r').continuousOn)).isClosed
  have hcover : ∀ t ∈ Icc c₀ d₀, ∃ r', K.EndsAsModule r' ∧ Γ (moduleCurve σ t) ∈ img r' :=
      fun t ht => by
    obtain ⟨hp, -⟩ := hband t ht
    rcases hK.shifted.1 _ ((depth_eq_one_iff hc hf hρ hφ₁ hb hw hΓ hp).2 (by
        rw [moduleCurve_fst, abs_div, abs_side, abs_of_pos (by norm_num : (0 : ℝ) < 4)])) with
      h | ⟨d, -, q, hq, he⟩
    · exact h
    by_cases hd : d ∈ range cpn
    · obtain ⟨d, rfl⟩ := hd
      rw [hpl _ _ hq] at he
      have hqe := inj hf hφ₁ hb hw hΓ
        (inBand_unitSquare hf hφ₁ hb hbw hw (straightSquare_mem _ hq)) hp he
      obtain ⟨⟨σ', rfl⟩, hq1⟩ := eq_of_straightSquare_abs hq (by
        rw [hqe, moduleCurve_fst, abs_div, abs_side, abs_of_pos (by norm_num : (0 : ℝ) < 4)])
      rw [show q = (2 / 3, q.2) from Prod.ext hq1 rfl, straightSquare_endVertex] at hqe
      obtain ⟨rfl, ht'⟩ := moduleCurve_inj hqe
      obtain ⟨x, hx⟩ := hvert σ'
      obtain ⟨m₁, a, m₂, -, -, -, -, -, h₁, h₂, e₁, e₂⟩ :=
        vertex hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins σ' hpl hx
      have hgap := (hmem ht).2
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hgap
      rcases hgap with h | h
      · refine ⟨m₁, h₁, 1, right_mem_Icc.2 zero_le_one, e₁.trans ?_⟩
        congr 2
        linarith [hq.2.1]
      · refine ⟨m₂, h₂, 0, left_mem_Icc.2 zero_le_one, e₂.trans ?_⟩
        congr 2
        linarith [hq.2.2]
    · exact absurd (apply_mem hΓ hp) (he ▸ hother d hd q hq)
  have hendm : RibbonGraphB.level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [RibbonGraphB.level]
  have hall : ∀ t ∈ Icc c₀ d₀, Γ (moduleCurve σ t) ∈ img r := by
    intro t ht
    by_contra hn
    obtain ⟨r', hr', hrm⟩ := hcover t ht
    set U₀ : Set X.carrier := ⋃ r'' ∈ {r'' | K.EndsAsModule r'' ∧ r'' ≠ r}, img r''
    have hU : IsClosed U₀ := (Set.toFinite _).isClosed_biUnion fun r'' _ => hcimg r''
    obtain ⟨t₁, ht₁, ⟨-, h1⟩, -, h2⟩ := isPreconnected_closed_iff.1
      (isPreconnected_Icc (a := c₀) (b := d₀))
      (Icc c₀ d₀ ∩ (Γ ∘ moduleCurve σ) ⁻¹' img r) (Icc c₀ d₀ ∩ (Γ ∘ moduleCurve σ) ⁻¹' U₀)
      (hγ.preimage_isClosed_of_isClosed isClosed_Icc (hcimg r))
      (hγ.preimage_isClosed_of_isClosed isClosed_Icc hU)
      (fun u hu => by
        obtain ⟨r'', hr'', hm⟩ := hcover u hu
        by_cases he : r'' = r
        · exact Or.inl ⟨hu, he ▸ hm⟩
        · exact Or.inr ⟨hu, mem_biUnion (show r'' ∈ {r'' | _ ∧ _} from ⟨hr'', he⟩) hm⟩)
      ⟨if e then d₀ else c₀, by cases e <;> simp [hcd.le], by cases e <;> simp [hcd.le],
        _, hendm, hend⟩
      ⟨t, ht, ht, mem_biUnion
        (show r' ∈ {r'' | _ ∧ _} from ⟨hr', fun h => hn (h ▸ hrm)⟩) hrm⟩
    obtain ⟨r'', ⟨hr'', hne⟩, s'', hs'', he''⟩ := mem_iUnion₂.1 h2
    obtain ⟨s₁, hs₁, he₁⟩ := h1
    exact hne (K.strand_injective r'' r s'' hs'' s₁ hs₁ (Prod.ext (he''.trans he₁.symm)
      ((hr''.slice hK.assembled hK.placed hs'').1.trans
        (hr.slice hK.assembled hK.placed hs₁).1.symm))).1
  have hgi : InjOn (fun s => (K.strand r s).1) (Icc 0 1) := fun s hs s' hs' h =>
    (K.strand_injective r r s hs s' hs' (Prod.ext h
      ((hr.slice hK.assembled hK.placed hs).1.trans
        (hr.slice hK.assembled hK.placed hs').1.symm))).2
  obtain ⟨a', b', ha', hab, hb', himg, hstart⟩ := exists_Icc_image_eq_of_subset
    (continuous_fst.comp_continuousOn (K.strand_contMDiffOn r).continuousOn) hgi hcd hγ hγi
    (by rintro _ ⟨t, ht, rfl⟩; exact hall t ht) zero_le_one
    (by
      cases e
      · exact Or.inl (by simpa [RibbonGraphB.level] using hend.symm)
      · exact Or.inr (by simpa [RibbonGraphB.level] using hend.symm))
  have hsub : Icc a' b' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha' hb'
  intro t ht
  obtain ⟨s, hs, h⟩ := (exists_runsAlong_of_image_eq Γ.isOpen_dom Γ.contMDiffOn
    (fun p hp => (Γ.bijective_diff hp).1) r hab hsub
    (fun s hs => hr.slice hK.assembled hK.placed (hsub hs)) hcd (fun t ht => (hband t ht).2)
    (fun t _ => ⟨differentiable_moduleCurve σ t, by
      rw [deriv_moduleCurve]
      cases σ <;> simp [side]⟩) hγi himg hstart).2 t ht
  exact ⟨s, hsub hs, h⟩

include hK hf hφ₁ hb hbw hw hc hρ hΓ hdom hins in
/-- At every time of a line there is a module ribbon with the colour of the line along it. -/
theorem exists_runsAlong_module (σ : Bool) {t : ℝ} (ht : t ∈ endTimes σ (w / b)) :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, K.EndsAsModule r ∧
      K.colouring.ribbon r = (bif σ then N.X else M.X) ∧
      K.RunsAlong r s Γ (moduleCurve σ) t := by
  obtain ⟨cpn, hpl, hvert, -⟩ := hK.coupons
  obtain ⟨x, hx⟩ := hvert σ
  obtain ⟨m₁, a, m₂, -, hc₁, -, hc₂, -, h₁, h₂, e₁, e₂⟩ :=
    vertex hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins σ hpl hx
  have hX : (bif σ then N else M).X = (bif σ then N.X else M.X) := by cases σ <;> rfl
  have h2 : 1 / 2 ≤ w / b := by rw [le_div_iff₀ hb.1]; linarith
  obtain ⟨hta, htg⟩ := ht
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at htg
  rcases htg with h | h
  · obtain ⟨s, hs, hrun⟩ := runsAlong_ray (σ := σ) hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins
      (show side σ / 2 - w / b < side σ / 2 - 1 / 40 by linarith)
      (fun u hu => ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        fun hu' => by linarith [hu.2, hu'.1]⟩) h₁
      (e := true) (by simpa [RibbonGraphB.level] using e₁) t
      ⟨by linarith [(abs_le.1 hta).1], h⟩
    exact ⟨m₁, s, hs, h₁, hc₁.trans hX, hrun⟩
  · obtain ⟨s, hs, hrun⟩ := runsAlong_ray (σ := σ) hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins
      (show side σ / 2 + 1 / 40 < side σ / 2 + w / b by linarith)
      (fun u hu => ⟨abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        fun hu' => by linarith [hu.1, hu'.2]⟩) h₂
      (e := false) (by simpa [RibbonGraphB.level] using e₂) t
      ⟨h, by linarith [(abs_le.1 hta).2]⟩
    exact ⟨m₂, s, hs, h₂, hc₂.trans hX, hrun⟩

include hK hf hφ₁ hb hbw hw hc hρ hΓ hdom hins in
/-- **The straight picture over the band**: over the band the figures of the network are shown by
the straight picture of the edge, continued by the lines of the two modules. -/
theorem isShownOver :
    IsShownOver (f '' closedBand w) (K.strandFigure D.height, K.couponFigure) Γ
      ((⋃ i, curveLines (straightCurve i) (Icc 0 1)
        ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).ribbon i)) ∪
        bandLines M.X N.X (w / b))
      (range fun d => ((fun z : unitSquare => straightSquare d z),
        Arrow.mk ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).coupon d))) := by
  obtain ⟨cpn, hpl, hvert, hedge, hother⟩ := hK.coupons
  obtain ⟨rA, hrA, hrest⟩ := hK.arms
  have h2 : 1 / 2 ≤ w / b := by rw [le_div_iff₀ hb.1]; linarith
  have hV := fun σ => vertex hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins σ hpl (hvert σ).choose_spec
  have harm : ∀ σ, K.colouring.ribbon (rA σ) = A ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
        K.RunsAlong (rA σ) s Γ (straightCurve (endArm σ)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
        K.RunsAlong (rA σ) s Γ (straightCurve (endArm σ)) t := fun σ => by
    obtain ⟨hslice, himg, hstart⟩ := hrA σ
    have hdom' : MapsTo (straightCurve (endArm σ)) (Icc 0 1) Γ.dom := fun t ht =>
      Γ.rect_subset (unitSquare_subset_columnRect (straightCurve_mem _ ht))
    refine ⟨?_, exists_runsAlong_of_image_eq Γ.isOpen_dom Γ.contMDiffOn
      (fun p hp => (Γ.bijective_diff hp).1) (rA σ) zero_lt_one subset_rfl hslice zero_lt_one hdom'
      (fun t _ => ⟨(contDiff_straightCurve _).differentiable (by simp) t,
        deriv_straightCurve_endArm_ne_zero σ t⟩)
      (fun t ht t' ht' h => injective_straightCurve_endArm σ (Γ.injOn (hdom' ht) (hdom' ht') h))
      himg hstart⟩
    obtain ⟨m₁, a, m₂, hl, -, ha, -, -, -, hm₂, -, e₂⟩ := hV σ
    have hq : ((1 / 3, 1) : ℝ × ℝ) ∈ unitSquare := ⟨⟨by norm_num, by norm_num⟩, by simp⟩
    have e : K.strand (rA σ) 0 = (K.plaque (cpn (endVertex σ)) (1 / 3, 1), 0) :=
      Prod.ext (by rw [hstart, hpl _ _ hq, straightCurve_endArm_zero])
        (hslice 0 (left_mem_Icc.2 zero_le_one)).1
    obtain ⟨e', top, hmem, h0, h1⟩ := K.strand_plaque _ _ 0 (left_mem_Icc.2 zero_le_one) _ hq e
    obtain rfl : top = true := by cases top <;> simp [RibbonGraphB.level] at h1 ⊢
    rw [hl.2] at hmem
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨e', -⟩ | ⟨e', -⟩
    · rw [e', ha]
    · have hd := hK.shifted.2.1 m₂ hm₂ 0 (left_mem_Icc.2 zero_le_one)
      rw [← e', e, hpl _ _ hq, depth_eq_one_iff hc hf hρ hφ₁ hb hw hΓ
        (inBand_unitSquare hf hφ₁ hb hbw hw (straightSquare_mem _ hq))] at hd
      have := (eq_of_straightSquare_abs hq hd).2
      norm_num at this
  refine (congrArg (fun L => IsShownOver _ _ _ L _)
    (straightLines_union_bandLines (![N.X, N.X, A, M.X, A, M.X]) A M.X N.X rfl h2)).mpr ?_
  refine isShownOver_of_runsAlong ?_ ?_ ?_ ?_
  · intro r s hs hS _
    by_cases hr : K.EndsAsModule r
    · obtain ⟨p, hp, he⟩ := exists_coord hb hΓ hS
      obtain ⟨σ, t, ht, rfl⟩ := mem_endTimes hK hc hf hρ hφ₁ hb hw hΓ hr hs hp he.symm
      obtain ⟨r', s', hs', hr', hcol, hrun⟩ :=
        exists_runsAlong_module hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins σ ht
      obtain ⟨rfl, rfl⟩ := K.strand_injective r r' s hs s' hs'
        ((Prod.ext he.symm (hr.slice hK.assembled hK.placed hs).1).trans hrun.1.symm)
      exact ⟨Sum.inr σ, t, ht, hcol, hrun⟩
    · by_cases hm : r ∈ range rA
      · obtain ⟨σ, rfl⟩ := hm
        obtain ⟨t, ht, hrun⟩ := (harm σ).2.1 s hs
        exact ⟨Sum.inl σ, t, ht, (harm σ).1, hrun⟩
      · exact absurd hS (hrest r hm hr s hs)
  · rintro (σ | σ) t ht
    · obtain ⟨s, hs, hrun⟩ := (harm σ).2.2 t ht
      exact ⟨apply_mem hΓ (inBand_unitSquare hf hφ₁ hb hbw hw (straightCurve_mem _ ht)),
        D.height_pos (Γ.mapsTo_interior (Γ.rect_subset
          (unitSquare_subset_columnRect (straightCurve_mem _ ht)))),
        rA σ, s, hs, (harm σ).1, hrun⟩
    · obtain ⟨r, s, hs, -, hcol, hrun⟩ :=
        exists_runsAlong_module hK hc hf hρ hφ₁ hb hbw hw hΓ hdom hins σ ht
      obtain ⟨hp, h1, h1'⟩ := inBand_moduleCurve hf hφ₁ hb hw ht.1
      exact ⟨apply_mem hΓ hp, D.height_pos (Γ.mapsTo_interior (hdom _ h1 h1')), r, s, hs, hcol,
        hrun⟩
  all_goals
    have hin : ∀ d, ∀ q ∈ unitSquare, K.plaque (cpn d) q ∈ f '' closedBand w := fun d q hq =>
      hpl d q hq ▸ apply_mem hΓ (inBand_unitSquare hf hφ₁ hb hbw hw (straightSquare_mem _ hq))
    have hsame : ∀ d, IsSameCoupon (fun q : unitSquare => Γ (straightSquare d q))
        fun q : unitSquare => K.plaque (cpn d) q := fun d => by
      simp only [← hpl d _ (Subtype.coe_prop _)]
      exact IsSameCoupon.refl _
    have harr : ∀ d,
        Arrow.mk ((edgeColouring (coaction A M.X) (coaction A N.X) (pairing A)).coupon d) =
          Arrow.mk (K.colouring.coupon (cpn d)) := fun d => by
      obtain ⟨-, -, -, -, -, -, -, h0, -⟩ := hV true
      obtain ⟨-, -, -, -, -, -, -, h1, -⟩ := hV false
      obtain ⟨_, _, -, -, -, h3⟩ := hK.assembled.1 (cpn 2)
      rw [hedge] at h3
      fin_cases d
      exacts [h0.symm, h1.symm, h3.symm]
  · intro d
    by_cases hd : d ∈ range cpn
    · obtain ⟨d, rfl⟩ := hd
      exact Or.inr ⟨hin d, _, mem_range_self d, harr d, hsame d⟩
    · exact Or.inl (hother d hd)
  · rintro _ ⟨d, rfl⟩
    exact ⟨cpn d, harr d, hin d, hsame d⟩

end ShowsEdge

end Network

end DefectTQFT.FRS

end
