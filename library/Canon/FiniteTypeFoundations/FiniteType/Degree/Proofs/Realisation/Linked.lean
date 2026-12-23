/-
The Y-graphs of a realisation are linked as its diagram.
-/
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkedClasses
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.LinkingTransfer
import Canon.Lemmas.FurtherNotions.Realisation.LinkedLeaves

/-!
# Realisations as linked families

The two leaves at an edge between vertices are the circles of the standard Hopf link in an oriented
ball, and each of them bounds a flat disc there.  So the Y-graphs of a realisation are linked as the
diagram.

## Main results

* `FiniteTypeFoundations.linksWith_hopfPoint`: the circles of the standard Hopf link.
* `FiniteTypeFoundations.exists_isLinkedFamily_of_isRealisation`: the leaves of a realisation.
-/

open Set Metric Clasper StrandChord FurtherTheorems.LMOFunctor
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

/-- The point of the plane of a circle of the standard Hopf link with the coordinate `w`. -/
def hopfPoint (b : Bool) (w : ℂ) : Space :=
  WithLp.toLp 2 (if b then ![1 + w.re, 0, -w.im] else ![w.re, w.im, 0])

theorem continuous_hopfPoint (b : Bool) : Continuous (hopfPoint b) := by
  unfold hopfPoint
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem hopfPoint_exp (b : Bool) (t : ℝ) : hopfPoint b (Circle.exp t : ℂ) = hopfCircle b 1 t := by
  simp [hopfPoint, hopfCircle, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The circles of the standard Hopf link have linking number one, so each of them is minus the
meridian of the other one. -/
theorem linksWith_hopfPoint : LinksWith (fun b z => hopfPoint b (z : ℂ)) (-1) := by
  refine linksWith_of_linkingIntegral (ε := 1) (fun b => ?_) (fun z z' e => ?_) ?_
  · simp only [hopfPoint_exp]
    refine contDiff_euclidean.2 fun i => ?_
    cases b <;> fin_cases i <;> simp [hopfCircle] <;> fun_prop
  · have h0 := congrArg (fun x : Space => x 0) e
    have h1 := congrArg (fun x : Space => x 1) e
    have h2 := congrArg (fun x : Space => x 2) e
    have hz : ∀ z : Circle, (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := fun z => by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have hz1 := hz z
    have hz2 := hz z'
    simp [hopfPoint] at h0 h1 h2
    rw [← h0, ← h1] at hz2
    rw [h2] at hz1
    nlinarith
  · have h : ∀ b, hopfCircle b 1 =
        fun t => Knot.hopfCurve (if b then 1 else 0) (if b then -t else t) := fun b => by
      funext t
      ext i
      cases b <;> fin_cases i <;> simp [hopfCircle, Knot.hopfCurve]
    simp only [hopfPoint_exp, h, if_true, Bool.false_eq_true, if_false]
    rw [Knot.linkingIntegral_comp_neg_left _ (Knot.periodic_hopfCurve _),
      Knot.linkingIntegral_hopfCurve (by decide)]
    simp

variable {g f n m : ℕ} {M : Cobordism g f} {D : Jacobi.Diagram (Fin n) (Fin m)}
  {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
  {S : Fin n → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- **The Y-graphs of a realisation are linked as the diagram.** -/
theorem exists_isLinkedFamily_of_isRealisation (h : IsRealisation D col P S) :
    ∃ ends χ leafAt leg,
      IsLinkedFamily (fun b z => hopfPoint b (z : ℂ)) D col P S ends χ leafAt leg := by
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have hD := FurtherNotions.Realisation.legsOnVertices h
  have hdisj := FurtherNotions.Realisation.pairwise_disjoint h
  obtain ⟨ends, χ, la, c, d, hA, hla, hslot, hc, hc0, hdi, hd, hpush, hball⟩ :=
    FurtherNotions.Realisation.exists_linkedLeaves h
  choose a ha using hD
  have ha' : ∀ l, D.pair (.inl (a l)) = .inr l := fun l => by rw [← ha, D.pair_pair]
  let leg : Fin m → ℝ × ℂ → P.space.carrier := fun l => χ (a l).1 (.inl (la (a l).1 (a l).2))
  have hleg : ∀ {v i l}, D.pair (.inl (v, i)) = .inr l → leg l = χ v (.inl (la v i)) :=
    fun {v i l} hl => by
      show χ (a l).1 (.inl (la (a l).1 (a l).2)) = _
      rw [show a l = (v, i) from Sum.inl_injective (by rw [← ha, ← hl, D.pair_pair])]
  have hn : ∀ z : Circle, ‖((101 / 100 : ℝ) : ℂ) * z‖ ∈ Icc (1 : ℝ) (3 / 2) := fun z => by
    norm_num [Circle.norm_coe]
  have hcont : ∀ v i, ContinuousOn (fun ζ : ℂ => χ v (.inl (la v i)) (0, ζ))
      {ζ | ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2)} := fun v i => ((hA v).1 _).continuousOn.comp
    (by fun_prop) fun ζ hζ => mem_leafDomain hζ
  have hmem : ∀ v i (ζ : ℂ), ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2) →
      χ v (.inl (la v i)) (0, ζ) ∈ (S v).leaf (la v i) := fun v i ζ hζ => by
    rw [(hA v).2.2.1, ← Complex.norm_mul_exp_arg_mul_I ζ]
    exact mem_image_of_mem _ (FurtherTheory.ClasperFusion.mem_stdAnnulus hζ _)
  have hinj : ∀ (x y : Fin n × Fin 3) (ζ ζ' : ℂ), ‖ζ‖ ∈ Icc (1 : ℝ) (3 / 2) →
      ‖ζ'‖ ∈ Icc (1 : ℝ) (3 / 2) → χ x.1 (.inl (la x.1 x.2)) (0, ζ) =
        χ y.1 (.inl (la y.1 y.2)) (0, ζ') → x = y ∧ ζ = ζ' := by
    rintro ⟨v, i⟩ ⟨w, j⟩ ζ ζ' hζ hζ' e
    obtain rfl : v = w := by_contra fun hvw => disjoint_left.1 (hdisj hvw)
      ((S v).leaf_subset_carrier _ (hmem v i ζ hζ))
      (e ▸ (S w).leaf_subset_carrier _ (hmem w j ζ' hζ'))
    obtain ⟨h1, h2⟩ := eq_of_leafChart_eq (hA v) (mem_leafDomain hζ) (mem_leafDomain hζ') hζ'.2 e
    exact ⟨Prod.ext rfl ((hla v).1 h1), congrArg Prod.snd h2⟩
  refine ⟨ends, χ, la, leg,
    { legsOnVertices := fun l => ⟨a l, ha l⟩
      isYGraph := FurtherNotions.Realisation.isYGraph h
      disjoint := hdisj
      isAtlas := hA
      bijective_leafAt := hla
      ends_leafAt := hslot
      exists_isPushOff := ⟨c, d, hc, hc0, hdi, hd, fun l => hpush _ _ l (ha' l)⟩
      continuousOn_leg := fun l => hcont _ _
      leg_inj := fun l l' ζ ζ' hζ hζ' e => ?_
      core_leg := fun v i l hl z => by rw [hleg hl]
      parallel_leg := fun v i l hl => ⟨fun _ z => leg l (0, ((101 / 100 : ℝ) : ℂ) * z),
        ?_, fun z => by rw [hleg hl], fun z => rfl, fun t _ z l' z' e => ?_⟩
      core_edge := fun a b hab => ?_
      disc_edge := fun a b hab => ?_ }⟩
  · obtain ⟨h1, h2⟩ := hinj _ _ ζ ζ' hζ hζ' e
    exact ⟨Sum.inr_injective (by rw [← ha', ← ha', h1]), h2⟩
  · exact ((hcont _ _).comp_continuous (by fun_prop) fun z => hn z.2).continuousOn
  · have h1 := congrArg norm (hinj _ _ _ (z' : ℂ) (hn z) (by norm_num [Circle.norm_coe]) e).2
    norm_num [Circle.norm_coe] at h1
  · obtain ⟨φ, s, hφ, hφi, hφo, -, -, hcirc⟩ := hball a b hab
    refine ⟨φ, s, hφ, hφi, hφo, fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hopfPoint_exp, hopfPoint_exp, Circle.coe_exp]
    exact ⟨(hcirc t).1, (hcirc t).2.2⟩
  · obtain ⟨φ, s, hφ, -, -, -, hmeet, hcirc⟩ := hball a b hab
    refine ⟨⟨fun w => φ (hopfPoint s w), hφ.contMDiff.continuous.comp
      ((continuous_hopfPoint s).comp continuous_subtype_val)⟩, fun z => ?_,
      fun x hxa hxb w z e => ?_⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact (congrArg φ (hopfPoint_exp s t)).trans (by rw [Circle.coe_exp, (hcirc t).1])
    · exact (hmeet x (not_disjoint_iff.2 ⟨_, hmem x.1 x.2 z (by norm_num [Circle.norm_coe]),
        _, e⟩)).elim hxa hxb

end FiniteTypeFoundations

end
