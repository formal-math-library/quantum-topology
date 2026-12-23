/-
Tests of `Clasper.LinkClass`: the relation is an equivalence relation and is finer than
equivalence relative to the end points, with which it agrees when there is no boundary; knots in
space; links of two circles in space; arcs in the annulus, which are classified by their winding;
string links in the thickened torus.
-/
import Canon.Clasper.LinkClass
import Canon.Clasper.Link.Sanity
import Canon.Lemmas.Clasper.AnnulusTurn
import Canon.Lemmas.Clasper.TorusTurn
import Canon.Lemmas.Knot.LinkingIntegral
import Mathlib.Analysis.Real.Pi.Bounds

namespace Clasper.LinkClassSanity

open scoped Manifold ContDiff
open Clasper.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-! ### The relation is an equivalence relation -/

/-- Every link is equivalent to itself relative to the boundary. -/
theorem equivalentRelBoundary_refl (γ : Link I M P c) : γ.EquivalentRelBoundary γ :=
  ⟨fun _ => Diffeomorph.refl I M ∞, contMDiff_snd, rfl, fun _ _ _ => rfl,
    fun _ => ⟨Diffeomorph.refl _ _ _, rfl, fun _ => rfl⟩,
    fun _ => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun _ => rfl⟩⟩

/-- Equivalence relative to the boundary is symmetric: the isotopy is run backwards. -/
theorem equivalentRelBoundary_symm {γ γ' : Link I M P c} (h : γ.EquivalentRelBoundary γ') :
    γ'.EquivalentRelBoundary γ := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  have hfix' : ∀ x ∈ I.boundary M, (ψ 1).symm x = x := fun x hx => by
    conv_lhs => rw [← hfix 1 x hx]
    exact (ψ 1).symm_apply_apply _
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => ((1 : ℝ) - p.1, (ψ 1).symm p.2)) :=
      (((contDiff_const.sub contDiff_id).contMDiff (f := fun x : ℝ => (1 : ℝ) - x)).comp
        contMDiff_fst).prodMk ((ψ 1).symm.contMDiff.comp contMDiff_snd)
    exact hsm.comp h1
  · ext x
    simp
  · intro t x hx
    change ψ (1 - t) ((ψ 1).symm x) = x
    rw [hfix' x hx, hfix _ x hx]
  · intro i
    obtain ⟨φ, hφ0, hφ⟩ := harc i
    refine ⟨φ.symm, ?_, fun t => ?_⟩
    · conv_lhs => rw [← hφ0]
      exact φ.symm_apply_apply _
    · change γ.arc i t = ψ (1 - 1) ((ψ 1).symm (γ'.arc i (φ.symm t)))
      rw [hφ, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply, sub_self, h0]
      rfl
  · intro j
    obtain ⟨φ, hφp, hφ⟩ := hcirc j
    refine ⟨φ.symm, fun s => ?_, fun s => ?_⟩
    · have h := hφp (φ.symm s)
      rw [φ.apply_symm_apply] at h
      rw [← h, φ.symm_apply_apply]
    · change γ.toFun j s = ψ (1 - 1) ((ψ 1).symm (γ'.toFun j (φ.symm s)))
      rw [hφ, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply, sub_self, h0]
      rfl

/-- Equivalence relative to the boundary is transitive: the two isotopies are composed. -/
theorem equivalentRelBoundary_trans {γ γ' γ'' : Link I M P c} (h : γ.EquivalentRelBoundary γ')
    (h' : γ'.EquivalentRelBoundary γ'') : γ.EquivalentRelBoundary γ'' := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  obtain ⟨ψ', hsm', h0', hfix', harc', hcirc'⟩ := h'
  refine ⟨fun t => (ψ t).trans (ψ' t), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (p.1, ψ p.1 p.2)) := contMDiff_fst.prodMk hsm
    exact hsm'.comp h1
  · change (ψ 0).trans (ψ' 0) = Diffeomorph.refl I M ∞
    rw [h0, h0']
    rfl
  · intro t x hx
    change ψ' t (ψ t x) = x
    rw [hfix t x hx, hfix' t x hx]
  · intro i
    obtain ⟨φ, hφ0, hφ⟩ := harc i
    obtain ⟨φ', hφ0', hφ'⟩ := harc' i
    refine ⟨φ'.trans φ, ?_, fun t => ?_⟩
    · change φ (φ' 0) = 0
      rw [hφ0', hφ0]
    · change γ''.arc i t = ψ' 1 (ψ 1 (γ.arc i (φ (φ' t))))
      rw [hφ', hφ]
  · intro j
    obtain ⟨φ, hφp, hφ⟩ := hcirc j
    obtain ⟨φ', hφp', hφ'⟩ := hcirc' j
    refine ⟨φ'.trans φ, fun s => ?_, fun s => ?_⟩
    · change φ (φ' (s + 2 * Real.pi)) = φ (φ' s) + 2 * Real.pi
      rw [hφp', hφp]
    · change γ''.toFun j s = ψ' 1 (ψ 1 (γ.toFun j (φ (φ' s))))
      rw [hφ', hφ]

/-- Equivalence relative to the boundary is an equivalence relation on the links of a pattern. -/
theorem equivalentRelBoundary_equivalence :
    Equivalence (EquivalentRelBoundary (I := I) (M := M) (P := P) (c := c)) :=
  ⟨equivalentRelBoundary_refl, equivalentRelBoundary_symm, equivalentRelBoundary_trans⟩

/-! ### The classes -/

/-- Two links have the same class in `L(P)` exactly when an ambient isotopy that fixes the
boundary pointwise carries one onto the other. -/
theorem mk_eq_mk_iff (γ γ' : Link I M P c) :
    LinkClass.mk γ = LinkClass.mk γ' ↔ γ.EquivalentRelBoundary γ' :=
  Quot.eq.trans equivalentRelBoundary_equivalence.eqvGen_iff

/-- Every element of `L(P)` is the class of a link of the pattern. -/
theorem mk_surjective :
    Function.Surjective (LinkClass.mk : Link I M P c → LinkClass I M P c) :=
  fun q => Quot.inductionOn q fun γ => ⟨γ, rfl⟩

/-! ### Comparison with equivalence relative to the end points -/

/-- An isotopy that fixes the boundary fixes the end points: links that are equivalent relative
to the boundary are equivalent. -/
theorem equivalent_of_equivalentRelBoundary {γ γ' : Link I M P c}
    (h : γ.EquivalentRelBoundary γ') : γ.Equivalent γ' := by
  obtain ⟨ψ, hsm, h0, hfix, harc, hcirc⟩ := h
  exact ⟨ψ, hsm, h0, fun t e => hfix t _ (γ.pattern_mem_boundary e), harc, hcirc⟩

/-- In a manifold without boundary the condition on the boundary is empty, and the relation is
equivalence of links. -/
theorem equivalentRelBoundary_iff_equivalent [BoundarylessManifold I M] (γ γ' : Link I M P c) :
    γ.EquivalentRelBoundary γ' ↔ γ.Equivalent γ' := by
  refine ⟨equivalent_of_equivalentRelBoundary, ?_⟩
  rintro ⟨ψ, hsm, h0, -, harc, hcirc⟩
  refine ⟨ψ, hsm, h0, fun t x hx => ?_, harc, hcirc⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (Set.notMem_empty x)

/-- The classes in `L(P)` map onto the classes of links up to equivalence relative to the end
points, the class of a link going to its class; without boundary the map is a bijection. -/
theorem exists_map_quot_equivalent :
    ∃ f : LinkClass I M P c → Quot (Equivalent (I := I) (M := M) (P := P) (c := c)),
      Function.Surjective f ∧ (∀ γ, f (LinkClass.mk γ) = Quot.mk _ γ) ∧
        (BoundarylessManifold I M → Function.Injective f) := by
  refine ⟨Quot.map id fun _ _ h => equivalent_of_equivalentRelBoundary h, ?_, fun _ => rfl, ?_⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ γ => exact ⟨LinkClass.mk γ, rfl⟩
  · intro hM q q' h
    induction q using Quot.inductionOn with
    | _ γ =>
      induction q' using Quot.inductionOn with
      | _ γ' =>
        have h1 : γ.Equivalent γ' := equivalent_equivalence.eqvGen_iff.1 (Quot.eq.1 h)
        exact (mk_eq_mk_iff γ γ').2 ((equivalentRelBoundary_iff_equivalent γ γ').2 h1)

/-! ### Knots in space -/

/-- In `ℝ³`, for the pattern of one circle, the classes are the knot types: the class of the
trefoil is not the class of the unknot. -/
theorem mk_leftTrefoil_ne_mk_unknot :
    LinkClass.mk Link.Sanity.leftTrefoil ≠ LinkClass.mk Link.Sanity.unknot := fun h =>
  Link.Sanity.not_equivalent_leftTrefoil_unknot
    (equivalent_of_equivalentRelBoundary ((mk_eq_mk_iff _ _).1 h))

/-- A translate of the unknot has the class of the unknot: an isotopy of space moves the one
onto the other, and the circles are compared up to changes of parameter that commute with the
full turn. -/
theorem mk_ofLink_translate_unknot (v : EuclideanSpace ℝ (Fin 3)) :
    LinkClass.mk (Link.ofLink (Knot.unknot.translate v) :
      Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 1) =
      LinkClass.mk (Link.ofLink Knot.unknot) :=
  (mk_eq_mk_iff _ _).2 ((equivalentRelBoundary_iff_equivalent _ _).2
    (equivalent_iff_isotopic_toLink.2 (Knot.Link.translate_isotopic Knot.unknot v)))

/-! ### Links of two circles in space -/

/-- In `ℝ³`, for the pattern of two circles, the class of the Hopf link is not the class of the
trivial link of two circles: the two circles of the Hopf link are linked, and one isotopy has to
move both circles of a link at once. -/
theorem mk_hopfLink_ne_mk_unlink :
    LinkClass.mk (Link.ofLink Knot.hopfLink :
      Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2) ≠
      LinkClass.mk (Link.ofLink (Knot.unlink 2)) := fun h =>
  Knot.not_isotopic_hopfLink_unlink (equivalent_iff_isotopic_toLink.1
    (equivalent_of_equivalentRelBoundary ((mk_eq_mk_iff _ _).1 h)))

/-- The circles of a link carry their directions: reversing one circle of the Hopf link gives a
link of another class, since a circle is compared with its image only up to changes of parameter
that commute with the full turn. -/
theorem mk_reorient_hopfLink_ne_mk_hopfLink :
    LinkClass.mk (Link.ofLink (Knot.hopfLink.reorient ![true, false]) :
      Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 2) ≠
      LinkClass.mk (Link.ofLink Knot.hopfLink) := fun h =>
  Knot.not_equivalent_reorient_hopfLink (Knot.Link.IsotopicB.equivalent
    (equivalent_iff_isotopic_toLink.1
      (equivalent_of_equivalentRelBoundary ((mk_eq_mk_iff _ _).1 h))))

/-! ### Arcs in the annulus -/

/-- Arcs in the annulus that are graphs of angle functions are classified by their winding: two
such arcs, from `(1, 0)` to `(1, 1)`, are equivalent relative to the boundary exactly when their
angles increase by the same amount from the bottom to the top.  When they do, a shear of the
annulus that fixes both boundary circles pointwise carries one onto the other. -/
theorem equivalentRelBoundary_iff_angle_sub_eq
    (γ γ' : Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0)
    {b b' : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (hγ : ∀ s : Set.Icc (0 : ℝ) 1, γ.arc 0 s = (Circle.exp (b s), s))
    (hγ' : ∀ s : Set.Icc (0 : ℝ) 1, γ'.arc 0 s = (Circle.exp (b' s), s)) :
    γ.EquivalentRelBoundary γ' ↔ b 1 - b 0 = b' 1 - b' 0 := by
  constructor
  · intro h
    exact (Link.Sanity.equivalent_iff_angle_sub_eq γ γ' hb hb' hγ hγ').1
      (equivalent_of_equivalentRelBoundary h)
  · intro h
    have he0 : Circle.exp (b 0) = 1 :=
      congrArg Prod.fst ((hγ 0).symm.trans (γ.arc_zero 0))
    have he0' : Circle.exp (b' 0) = 1 :=
      congrArg Prod.fst ((hγ' 0).symm.trans (γ'.arc_zero 0))
    have hδ : Circle.exp (b' 0 - b 0) = 1 := by
      rw [Circle.exp_sub, he0, he0', div_one]
    have hd : ContDiff ℝ ∞ fun s => b' s - b s - (b' 0 - b 0) :=
      (hb'.sub hb).sub contDiff_const
    refine ⟨annulusShear _ hd, contMDiff_annulusShear _ hd, annulusShear_zero _ hd,
      fun t q hq => annulusShear_apply_of_mem_boundary _ hd (by ring) (by linarith) t hq, ?_,
      fun j => j.elim0⟩
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨Diffeomorph.refl _ _ _, rfl, fun t => ?_⟩
    change γ'.arc 0 t = annulusShear _ hd 1 (γ.arc 0 t)
    rw [hγ, hγ', annulusShear_apply]
    refine Prod.ext ?_ rfl
    change Circle.exp (b' t) =
      Circle.exp (1 * (b' t - b t - (b' 0 - b 0))) * Circle.exp (b t)
    rw [← Circle.exp_add]
    have h2 : 1 * (b' (t : ℝ) - b t - (b' 0 - b 0)) + b t = b' t - (b' 0 - b 0) := by ring
    rw [h2, Circle.exp_sub, hδ, div_one]

/-- For graph arcs in the annulus, a manifold with boundary, the two relations agree: the arcs
are equivalent relative to the boundary exactly when they are equivalent relative to their end
points. -/
theorem equivalentRelBoundary_iff_equivalent_of_graph
    (γ γ' : Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
      (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0)
    {b b' : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb' : ContDiff ℝ ∞ b')
    (hγ : ∀ s : Set.Icc (0 : ℝ) 1, γ.arc 0 s = (Circle.exp (b s), s))
    (hγ' : ∀ s : Set.Icc (0 : ℝ) 1, γ'.arc 0 s = (Circle.exp (b' s), s)) :
    γ.EquivalentRelBoundary γ' ↔ γ.Equivalent γ' :=
  (equivalentRelBoundary_iff_angle_sub_eq γ γ' hb hb' hγ hγ').trans
    (Link.Sanity.equivalent_iff_angle_sub_eq γ γ' hb hb' hγ hγ').symm

/-- The arcs that turn `m` and `n` times around the annulus have the same class only for
`m = n`: the pattern of one arc from the lower to the upper boundary circle has infinitely many
classes. -/
theorem mk_annulusTurn_eq_iff (m n : ℤ) :
    LinkClass.mk (annulusTurn m) = LinkClass.mk (annulusTurn n) ↔ m = n := by
  rw [mk_eq_mk_iff, equivalentRelBoundary_iff_angle_sub_eq (annulusTurn m) (annulusTurn n)
    (b := fun s => 2 * Real.pi * m * s) (b' := fun s => 2 * Real.pi * n * s)
    (contDiff_const.mul contDiff_id) (contDiff_const.mul contDiff_id)
    (annulusTurn_arc m) (annulusTurn_arc n)]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * (n : ℝ) := by linarith
    exact_mod_cast mul_left_cancel₀ hpi h1
  · rintro rfl
    rfl

/-- Two different links in one class: the radial segment and the arc through the points of angle
`s * (1 - s)`, which leaves the segment and comes back to it, have the same class, although at
the height `1 / 2` the second arc is not on the segment. -/
theorem mk_annulusTurn_zero_eq_mk_annulusBend :
    LinkClass.mk (annulusTurn 0) = LinkClass.mk annulusBend ∧
      annulusBend.arc 0 ⟨1 / 2, by norm_num, by norm_num⟩ ∉ Set.range ((annulusTurn 0).arc 0) := by
  constructor
  · rw [mk_eq_mk_iff, equivalentRelBoundary_iff_angle_sub_eq (annulusTurn 0) annulusBend
      (b := fun s => 2 * Real.pi * (0 : ℤ) * s) (b' := fun s => s * (1 - s))
      (contDiff_const.mul contDiff_id) (contDiff_id.mul (contDiff_const.sub contDiff_id))
      (annulusTurn_arc 0) annulusBend_arc]
    simp
  · rintro ⟨s, hs⟩
    rw [annulusTurn_arc, annulusBend_arc] at hs
    have h1 : Circle.exp ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
      have := congrArg Prod.fst hs
      simpa using this.symm
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
    have hpi := Real.pi_gt_three
    have hk' : (k : ℝ) * (2 * Real.pi) = 1 / 4 := by rw [← hk]; norm_num
    rcases lt_trichotomy k 0 with hneg | rfl | hpos
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith
    · norm_num at hk'
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith

/-! ### String links in the thickened torus -/

/-- In the thickened torus, a 3-manifold with boundary, the string links on one string that run
`m` and `n` times around the first circle have the same class only for `m = n`: an isotopy that
fixes the boundary moves the arc by a homotopy with fixed end points, which keeps the number of
turns. -/
theorem mk_torusTurn_eq_iff (m n : ℤ) :
    LinkClass.mk (torusTurn m) = LinkClass.mk (torusTurn n) ↔ m = n := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  obtain ⟨ψ, hsm, hψ0, hfix, harc, -⟩ := (mk_eq_mk_iff _ _).1 h
  obtain ⟨φ, hφ0, hφ⟩ := harc 0
  have hφ1 := diffeomorph_Icc_apply_one hφ0
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := Set.projIcc_left _
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := Set.projIcc_right _
  have hcφ : Continuous fun s : ℝ => φ (Set.projIcc 0 1 zero_le_one s) :=
    φ.continuous.comp continuous_projIcc
  have hc : Continuous fun s : ℝ => (torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one s)) :=
    ((torusTurn m).continuous_arc 0).comp hcφ
  have hF : Continuous fun p : ℝ × ℝ =>
      (ψ p.1 ((torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one p.2)))).1.1 :=
    continuous_fst.comp (continuous_fst.comp
      (hsm.continuous.comp (continuous_fst.prodMk (hc.comp continuous_snd))))
  have hside0 : ∀ t, ψ t ((torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one 0))) =
      (((1 : Circle), (1 : Circle)), (0 : unitInterval)) := by
    intro t
    rw [hp0, hφ0, (torusTurn m).arc_zero]
    exact hfix t _ ((torusTurn m).pattern_mem_boundary (0, false))
  have hside1 : ∀ t, ψ t ((torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one 1))) =
      (((1 : Circle), (1 : Circle)), (1 : unitInterval)) := by
    intro t
    rw [hp1, hφ1, (torusTurn m).arc_one]
    exact hfix t _ ((torusTurn m).pattern_mem_boundary (0, true))
  have key := Circle.angle_sub_eq_of_homotopy_rel hF
    (fun t => by simp only [hside0]) (fun t => by simp only [hside1])
    (β := fun s => 2 * Real.pi * m * (φ (Set.projIcc 0 1 zero_le_one s) : ℝ))
    (β' := fun s => 2 * Real.pi * n * (Set.projIcc 0 1 zero_le_one s : ℝ))
    (continuous_const.mul (continuous_subtype_val.comp hcφ))
    (continuous_const.mul (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one))))
    (fun s => by
      change (ψ 0 ((torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1.1 = _
      rw [hψ0, torusTurn_arc]
      rfl)
    (fun s => by
      change (ψ 1 ((torusTurn m).arc 0 (φ (Set.projIcc 0 1 zero_le_one s)))).1.1 = _
      rw [← hφ, torusTurn_arc])
  simp only [hp0, hp1, hφ0, hφ1] at key
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h1 : (2 * Real.pi) * (m : ℝ) = (2 * Real.pi) * (n : ℝ) := by
    simpa using key
  exact_mod_cast mul_left_cancel₀ hpi h1

/-! ### The two families of examples, spelled out -/

/-- The arcs in the annulus, spelled out.  In the annulus `S¹ × [0, 1]`, for the pattern of one
arc from the point `(1, 0)` of the lower boundary circle to the point `(1, 1)` of the upper one,
there are links whose arcs are `s ↦ (exp (2π i n s), s)`, for every integer `n`, and two of them
have the same class only when they turn the same number of times. -/
theorem exists_link_annulus_mk_eq_iff :
    ∃ γ : ℤ → Link ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1)
        (fun e : Fin 1 × Bool => ((1 : Circle), if e.2 then (1 : unitInterval) else 0)) 0,
      (∀ (n : ℤ) (s : Set.Icc (0 : ℝ) 1),
          (γ n).arc 0 s = (Circle.exp (2 * Real.pi * n * s), s)) ∧
        ∀ m n : ℤ, LinkClass.mk (γ m) = LinkClass.mk (γ n) ↔ m = n :=
  ⟨annulusTurn, annulusTurn_arc, mk_annulusTurn_eq_iff⟩

/-- The string links in the thickened torus, spelled out.  In the 3-manifold with boundary
`(S¹ × S¹) × [0, 1]`, for the pattern of one string from the point `((1, 1), 0)` of the lower
boundary torus to the point `((1, 1), 1)` of the upper one, there are string links whose arcs are
`t ↦ ((exp (2π i m t), 1), t)`, for every integer `m`, and two of them have the same class only
when they run the same number of times around the first circle: the set `L(Σ, 1)` of the
thickened torus is infinite. -/
theorem exists_link_thickenedTorus_mk_eq_iff :
    ∃ γ : ℤ → Link (((𝓡 1).prod (𝓡 1)).prod (𝓡∂ 1)) ((Circle × Circle) × unitInterval)
        (fun e : Fin 1 × Bool =>
          (((1 : Circle), (1 : Circle)), if e.2 then (1 : unitInterval) else 0)) 0,
      (∀ (m : ℤ) (t : unitInterval),
          (γ m).arc 0 t = ((Circle.exp (2 * Real.pi * m * (t : ℝ)), (1 : Circle)), t)) ∧
        ∀ m n : ℤ, LinkClass.mk (γ m) = LinkClass.mk (γ n) ↔ m = n :=
  ⟨torusTurn, torusTurn_arc, mk_torusTurn_eq_iff⟩

end Clasper.LinkClassSanity
