/-
The preimage of a skeleton in a quotient covering as a cell attachment.
-/
import Canon.Lemmas.CWComplex.SkeletonGluing
import Canon.AlgebraicTopology.CellularChain
import Canon.EulerStructure.FundamentalFamily
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifted skeleton of a quotient covering is glued from cells

Let `X` be a CW complex, `p : E → X` the quotient covering of a free and properly discontinuous
action of a group `G` on `E`, and choose a lift `f.lift n i` to `E` of the characteristic map of
every cell of `X` (a fundamental family). The preimage `p ⁻¹' X^n` of the `n`-skeleton is then
obtained from the preimage of the `(n-1)`-skeleton by attaching one closed `n`-ball for every
pair of an `n`-cell `i` of `X` and an element `g` of `G`, along the translate `g • f.lift n i`.

* `Topology.RelCWComplex.exists_cellAttachment_lifted`: the translates of the lifted
  characteristic maps, as continuous maps into the preimage of the `n`-skeleton, cover it
  outside the preimage of the `(n-1)`-skeleton, are injective and open on the open balls with
  pairwise disjoint images, and carry every deformation of the ball fixing the sphere to one
  deformation of the preimage of the `n`-skeleton. This is the statement of
  `Topology.RelCWComplex.exists_cellAttachment` one level up in the covering.
-/

open Set Metric

universe u

namespace Topology.RelCWComplex

variable {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {p : E → X} {G : Type*} [Group G] [MulAction G E]

/-- In a quotient covering `p : E → X` of a CW complex with group `G`, the preimage of the
skeleton of the cells of dimension at most `n`, as a space of its own, is obtained from the
preimage of the skeleton of the cells of dimension less than `n` by attaching closed unit balls
indexed by the pairs of an `n`-cell `i` and a group element `g`. The translates
`g • f.lift n i` of the lifted characteristic maps of a fundamental family `f` form a family
`Ψ` of continuous maps into the bigger preimage such that: the smaller preimage is closed; every
point outside it lies in the image of some `Ψ j`; the `Ψ j` are jointly injective on the points
of norm less than one; each `Ψ j` carries the open subsets of the closed ball that consist of
points of norm less than one to open sets; the union of the images of the closed balls of radius
one half is closed; and every deformation `γ` of the closed ball that starts at the identity
and fixes the sphere is carried by all the `Ψ j` at once to one deformation of the bigger
preimage that starts at the identity and fixes the smaller one. -/
theorem exists_cellAttachment_lifted (hp : IsQuotientCoveringMap p G)
    (f : Topology.CWComplex.FundamentalFamily p) (n : ℕ) :
    ∃ Ψ : cell (univ : Set X) n × G →
        C(closedBall (0 : Fin n → ℝ) 1, ↥(liftedSkeletonLT p (univ : Set X) (n + 1))),
      (∀ (i : cell (univ : Set X) n) (g : G) (x : closedBall (0 : Fin n → ℝ) 1),
        (Ψ (i, g) x : E) = g • f.lift n i x) ∧
      IsClosed {y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1)) |
        (y : E) ∈ liftedSkeletonLT p (univ : Set X) n} ∧
      (∀ y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1)),
        (y : E) ∉ liftedSkeletonLT p (univ : Set X) n → ∃ j x, Ψ j x = y) ∧
      (∀ (j j' : cell (univ : Set X) n × G) (x y : closedBall (0 : Fin n → ℝ) 1),
        ‖(x : Fin n → ℝ)‖ < 1 → ‖(y : Fin n → ℝ)‖ < 1 → Ψ j x = Ψ j' y → j = j' ∧ x = y) ∧
      (∀ (j : cell (univ : Set X) n × G) (U : Set (closedBall (0 : Fin n → ℝ) 1)), IsOpen U →
        (∀ x ∈ U, ‖(x : Fin n → ℝ)‖ < 1) → IsOpen (Ψ j '' U)) ∧
      IsClosed (⋃ j, Ψ j '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) ∧
      ∀ γ : C(closedBall (0 : Fin n → ℝ) 1 × unitInterval, closedBall (0 : Fin n → ℝ) 1),
        (∀ x, γ (x, 0) = x) →
        (∀ (x : closedBall (0 : Fin n → ℝ) 1) (s : unitInterval),
          ‖(x : Fin n → ℝ)‖ = 1 → γ (x, s) = x) →
        ∃ Γ : C(↥(liftedSkeletonLT p (univ : Set X) (n + 1)) × unitInterval,
            ↥(liftedSkeletonLT p (univ : Set X) (n + 1))),
          (∀ y, Γ (y, 0) = y) ∧
          (∀ (y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) (s : unitInterval),
            (y : E) ∈ liftedSkeletonLT p (univ : Set X) n → Γ (y, s) = y) ∧
          ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1)
            (s : unitInterval), Γ (Ψ j x, s) = Ψ j (γ (x, s)) := by
  classical
  have hcov : IsCoveringMap p := hp.isCoveringMap
  have hpc : Continuous p := hcov.continuous
  have : ContinuousConstSMul G E := hp.toContinuousConstSMul
  have : IsCancelSMul G E := hp.isCancelSMul
  obtain ⟨Ψd, hΨd, -, hcoverd, hopend, hclosedd, hdefd⟩ :=
    exists_cellAttachment (C := (univ : Set X)) n
  have hmem : ∀ e : E, e ∈ liftedSkeletonLT p (univ : Set X) (n + 1) ↔
      p e ∈ (skeletonLT (univ : Set X) (n + 1) : Set X) := fun e => by
    unfold liftedSkeletonLT
    rw [mem_preimage, Nat.cast_add_one]
  -- the restriction of the projection to the skeleta
  let q : C(↥(liftedSkeletonLT p (univ : Set X) (n + 1)),
      ↥(skeletonLT (univ : Set X) (n + 1) : Set X)) :=
    ⟨fun y => ⟨p y, (hmem y).1 y.2⟩, (hpc.comp continuous_subtype_val).subtype_mk _⟩
  let Ψ : cell (univ : Set X) n × G →
      C(closedBall (0 : Fin n → ℝ) 1, ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) :=
    fun j => ⟨fun x => ⟨j.2 • f.lift n j.1 x, (hmem _).2 (by
        rw [hp.map_smul, f.apply_lift]
        exact closedCell_subset_skeletonLT n j.1 ⟨x, x.2, rfl⟩)⟩,
      ((continuous_const_smul j.2).comp (f.lift n j.1).continuous).subtype_mk _⟩
  have hpΨ : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      p (Ψ j x : E) = map n j.1 x := fun j x => by
    show p (j.2 • f.lift n j.1 x) = _
    rw [hp.map_smul, f.apply_lift]
  have hqΨ : ∀ (j : cell (univ : Set X) n × G) (x : closedBall (0 : Fin n → ℝ) 1),
      q (Ψ j x) = Ψd j.1 x := fun j x => Subtype.ext (by
    rw [hΨd]
    exact hpΨ j x)
  -- the fibre of the projection over a point of a cell is an orbit
  have hfib : ∀ (y : ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) (i : cell (univ : Set X) n)
      (x : closedBall (0 : Fin n → ℝ) 1), q y = Ψd i x → ∃ g : G, Ψ (i, g) x = y := by
    intro y i x h
    have h1 : p (y : E) = p (f.lift n i x) := by
      have h2 := congrArg Subtype.val h
      rw [hΨd] at h2
      rw [f.apply_lift]
      exact h2
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h1
    exact ⟨g, Subtype.ext hg⟩
  refine ⟨Ψ, fun i g x => rfl, ?_, fun y hy => ?_, fun j j' x y hx hy hxy => ?_,
    fun j U hU hU1 => ?_, ?_, fun γ hγ0 hγ => ?_⟩
  · exact ((skeletonLT (univ : Set X) n).closed.preimage hpc).preimage continuous_subtype_val
  · obtain ⟨i, x, hix⟩ := hcoverd (q y) hy
    obtain ⟨g, hg⟩ := hfib y i x hix.symm
    exact ⟨(i, g), x, hg⟩
  · have h1 : map n j.1 (x : Fin n → ℝ) = map n j'.1 (y : Fin n → ℝ) := by
      rw [← hpΨ j x, ← hpΨ j' y, hxy]
    obtain ⟨h2, h3⟩ := eq_of_map_eq_map (mem_ball_zero_iff.2 hx) (mem_ball_zero_iff.2 hy) h1
    have h4 : x = y := Subtype.ext h3
    subst h4
    obtain ⟨i, g⟩ := j
    obtain ⟨i', g'⟩ := j'
    simp only at h2
    subst h2
    have h5 : g • f.lift n i x = g' • f.lift n i x := congrArg Subtype.val hxy
    exact ⟨by rw [IsCancelSMul.right_cancel _ _ _ h5], rfl⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨V, hV, hVdisj⟩ := hp.disjoint (Ψ j x₀ : E)
    obtain ⟨V', hV'V, hV'open, hx₀V'⟩ := mem_nhds_iff.1 hV
    set U' : Set (closedBall (0 : Fin n → ℝ) 1) := U ∩ (fun x => (Ψ j x : E)) ⁻¹' V' with hU'
    have hU'open : IsOpen U' :=
      hU.inter (hV'open.preimage (continuous_subtype_val.comp (Ψ j).continuous))
    have hW : IsOpen (Ψd j.1 '' U') := hopend j.1 U' hU'open fun x hx => hU1 x hx.1
    have hset : Ψ j '' U' = (Subtype.val ⁻¹' V') ∩ q ⁻¹' (Ψd j.1 '' U') := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.2, x, hx, (hqΨ j x).symm⟩
      · rintro ⟨hyV, x, hx, hxy⟩
        obtain ⟨g, hg⟩ := hfib y j.1 x hxy.symm
        have h1 : (y : E) = (g * j.2⁻¹) • (Ψ j x : E) := by
          rw [← hg]
          show g • f.lift n j.1 x = (g * j.2⁻¹) • (j.2 • f.lift n j.1 x)
          rw [mul_smul, inv_smul_smul]
        have h2 : g * j.2⁻¹ = 1 := hVdisj _ ⟨y, ⟨Ψ j x, hV'V hx.2, h1.symm⟩, hV'V hyV⟩
        refine ⟨x, hx, Subtype.ext ?_⟩
        rw [h1, h2, one_smul]
    have hnhds : Ψ j '' U' ∈ nhds (Ψ j x₀) := by
      rw [hset]
      exact ((hV'open.preimage continuous_subtype_val).inter
        (hW.preimage q.continuous)).mem_nhds ⟨hx₀V', x₀, ⟨hx₀, hx₀V'⟩, (hqΨ j x₀).symm⟩
    exact Filter.mem_of_superset hnhds (image_mono inter_subset_left)
  · have : (⋃ j, Ψ j '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) =
        q ⁻¹' (⋃ i, Ψd i '' {x | ‖(x : Fin n → ℝ)‖ ≤ 2⁻¹}) := by
      ext y
      simp only [mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨j, x, hx, rfl⟩
        exact ⟨j.1, x, hx, (hqΨ j x).symm⟩
      · rintro ⟨i, x, hx, hxy⟩
        obtain ⟨g, hg⟩ := hfib y i x hxy.symm
        exact ⟨(i, g), x, hx, hg⟩
    rw [this]
    exact hclosedd.preimage q.continuous
  · obtain ⟨Γd, hΓdB, hΓdΨ⟩ := hdefd γ hγ
    have hΓd0 : ∀ y, Γd (y, 0) = y := by
      intro y
      by_cases hy : (y : X) ∈ (skeletonLT (univ : Set X) n : Set X)
      · exact hΓdB y 0 hy
      · obtain ⟨i, x, rfl⟩ := hcoverd y hy
        rw [hΓdΨ, hγ0]
    let H : C(unitInterval × ↥(liftedSkeletonLT p (univ : Set X) (n + 1)), X) :=
      ⟨fun sy => (Γd (q sy.2, sy.1) : X), continuous_subtype_val.comp (Γd.continuous.comp
        ((q.continuous.comp continuous_snd).prodMk continuous_fst))⟩
    let incl : C(↥(liftedSkeletonLT p (univ : Set X) (n + 1)), E) :=
      ⟨Subtype.val, continuous_subtype_val⟩
    have H0 : ∀ y, H (0, y) = p (incl y) := fun y => by
      show (Γd (q y, 0) : X) = p y
      rw [hΓd0]
      rfl
    have hL : ∀ s y, p (hcov.liftHomotopy H incl H0 (s, y)) = (Γd (q y, s) : X) := fun s y =>
      congrFun (hcov.liftHomotopy_lifts H incl H0) (s, y)
    have hL0 : ∀ y, hcov.liftHomotopy H incl H0 (0, y) = (y : E) := fun y =>
      hcov.liftHomotopy_zero H incl H0 y
    let Γ : C(↥(liftedSkeletonLT p (univ : Set X) (n + 1)) × unitInterval,
        ↥(liftedSkeletonLT p (univ : Set X) (n + 1))) :=
      ⟨fun ys => ⟨hcov.liftHomotopy H incl H0 (ys.2, ys.1), (hmem _).2 (by
          rw [hL]
          exact (Γd _).2)⟩,
        ((hcov.liftHomotopy H incl H0).continuous.comp continuous_swap).subtype_mk _⟩
    refine ⟨Γ, fun y => Subtype.ext (hL0 y), fun y s hy => ?_, fun j x s => ?_⟩
    · have h := hcov.eq_of_comp_eq (A := unitInterval)
        (g₁ := fun s => hcov.liftHomotopy H incl H0 (s, y)) (g₂ := fun _ => (y : E))
        ((hcov.liftHomotopy H incl H0).continuous.comp (Continuous.prodMk_left y))
        continuous_const (funext fun s => by
          show p (hcov.liftHomotopy H incl H0 (s, y)) = p y
          rw [hL, hΓdB (q y) s hy]
          rfl) 0 (hL0 y)
      exact Subtype.ext (congrFun h s)
    · have h := hcov.eq_of_comp_eq (A := unitInterval)
        (g₁ := fun s => hcov.liftHomotopy H incl H0 (s, Ψ j x))
        (g₂ := fun s => (Ψ j (γ (x, s)) : E))
        ((hcov.liftHomotopy H incl H0).continuous.comp (Continuous.prodMk_left _))
        (continuous_subtype_val.comp ((Ψ j).continuous.comp
          (γ.continuous.comp (Continuous.prodMk_right x)))) (funext fun s => by
          show p (hcov.liftHomotopy H incl H0 (s, Ψ j x)) = p (Ψ j (γ (x, s)))
          rw [hL, hqΨ, hΓdΨ, hpΨ, hΨd]) 0 (by
          show hcov.liftHomotopy H incl H0 (0, Ψ j x) = (Ψ j (γ (x, 0)) : E)
          rw [hL0, hγ0])
      exact Subtype.ext (congrFun h s)

end Topology.RelCWComplex
