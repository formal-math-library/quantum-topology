import Canon.Lemmas.ComplementaryLemmas.EtaEssential.NullHomotopy
import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# The Hopf map is not stably trivial

The class `η` of the Hopf map in the first stable stem is not zero.
-/

open CategoryTheory Limits OnePoint Function SymmetricSpectrum Topology
open FurtherTheory.StableConjugation
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.EtaEssential

/-- The finite values of the smash product of a sphere and the circle. -/
theorem sphereSmash_eq_coe_iff {n : ℕ} (x : sphere n) (y : sphere 1) (a : Fin (n + 1) → ℝ) :
    sphereSmash n 1 (x, y) = (a : sphere (n + 1)) ↔
      x = ((Fin.init a : Fin n → ℝ) : sphere n) ∧
        y = ((fun _ => a (Fin.last n) : Fin 1 → ℝ) : sphere 1) := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_false (infty_ne_coe _) fun h => infty_ne_coe _ h.1
  | coe u => induction y using OnePoint.rec with
    | infty => exact iff_of_false (infty_ne_coe _) fun h => infty_ne_coe _ h.2
    | coe v =>
      rw [coe_injective.eq_iff, coe_injective.eq_iff]
      refine (coe_injective.eq_iff (a := Fin.append u v)).trans ?_
      rw [Fin.append_right_eq_snoc]
      constructor
      · rintro rfl
        refine ⟨(Fin.init_snoc (α := fun _ => ℝ) _ _).symm, funext fun i => ?_⟩
        rw [Fin.snoc_last, Subsingleton.elim i 0]
      · rintro ⟨rfl, rfl⟩
        exact Fin.snoc_init_self a

/-- The smash product is infinite when one of the factors is. -/
theorem sphereSmash_eq_infty_iff {n : ℕ} (x : sphere n) (y : sphere 1) :
    sphereSmash n 1 (x, y) = ∞ ↔ x = ∞ ∨ y = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_true rfl (Or.inl rfl)
  | coe u => induction y using OnePoint.rec with
    | infty => exact iff_of_true rfl (Or.inr rfl)
    | coe v => exact iff_of_false (coe_ne_infty _) (by simp)

/-- Points of a one-point compactification with the same finite values are equal. -/
theorem eq_of_forall_eq_coe_iff {X : Type*} {x y : OnePoint X}
    (h : ∀ a : X, x = (a : OnePoint X) ↔ y = (a : OnePoint X)) : x = y := by
  induction x using OnePoint.rec with
  | infty => induction y using OnePoint.rec with
    | infty => rfl
    | coe v => exact (h v).2 rfl
  | coe u => exact ((h u).1 rfl).symm

/-- The circle coordinate in terms of the collapse of the interval. -/
theorem circleCoord_eq_cubeToSphere (t : I) : circleCoord.1 t = cubeToSphere 0 fun _ => t :=
  eq_of_forall_eq_coe_iff fun a => by
    rw [cubeToSphere_eq_coe_iff, Fin.forall_fin_one]
    exact Eq.congr_right (congrArg OnePoint.some (funext fun i =>
      congrArg a (Subsingleton.elim i 0)))

/-- The fundamental loop of a sphere is the collapse of the cube. -/
theorem fundamentalLoop_eq_coe_iff : ∀ (d : ℕ) (t : Fin d → I) (a : Fin d → ℝ),
    fundamentalLoop d t = (a : sphere d) ↔
      ∀ i, circleCoord.1 (t i) = ((fun _ => a i : Fin 1 → ℝ) : sphere 1)
  | 0, _, a => iff_of_true (congrArg OnePoint.some (Subsingleton.elim _ a)) fun i => i.elim0
  | d + 1, t, a => by
    refine (sphereSmash_eq_coe_iff (fundamentalLoop d (Fin.init t)) (circleCoord.1 (t (Fin.last d)))
      a).trans ?_
    rw [fundamentalLoop_eq_coe_iff d, Fin.forall_fin_succ']
    rfl

/-- The fundamental loop of a sphere is the collapse of the cube. -/
theorem fundamentalLoop_succ_apply (d : ℕ) (t : Fin (d + 1) → I) :
    fundamentalLoop (d + 1) t = cubeToSphere d t :=
  eq_of_forall_eq_coe_iff fun a =>
    (fundamentalLoop_eq_coe_iff (d + 1) t a).trans (cubeToSphere_eq_coe_iff d t a).symm

/-- The circle coordinate is infinite at the end points of the interval. -/
theorem circleCoord_eq_infty_iff (t : I) : circleCoord.1 t = ∞ ↔ t = 0 ∨ t = 1 := by
  rw [circleCoord_eq_cubeToSphere, cubeToSphere_eq_infty_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- The circle coordinate is injective in the interior of the interval. -/
theorem eq_of_circleCoord_eq {t t' : I} (h : circleCoord.1 t = circleCoord.1 t') :
    t = t' ∨ circleCoord.1 t = ∞ := by
  rw [circleCoord_eq_cubeToSphere, circleCoord_eq_cubeToSphere] at h
  refine (eq_or_mem_boundary h).imp (fun h => congrFun h 0) fun h => ?_
  rw [circleCoord_eq_cubeToSphere, cubeToSphere_eq_infty_iff]
  exact h.1

/-- The smash product of a collapse with the circle coordinate of a further coordinate of the
cube. -/
def smashCircle {X : Type*} [TopologicalSpace X] {k n : ℕ}
    (κ : C(OnePoint X × (Fin k → I), sphere n)) :
    C(OnePoint X × (Fin (k + 1) → I), sphere (n + 1)) :=
  (sphereSmash n 1).comp ⟨fun p => (κ (p.1, Fin.init p.2), circleCoord.1 (p.2 (Fin.last k))), by
    have : Continuous fun p : OnePoint X × (Fin (k + 1) → I) => (Fin.init p.2 : Fin k → I) :=
      continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
    fun_prop⟩

/-- This is again a collapse. -/
theorem IsBoxCollapse.smashCircle {X : Type*} [TopologicalSpace X] {k n : ℕ}
    {κ : C(OnePoint X × (Fin k → I), sphere n)} (h : IsBoxCollapse κ ∞) :
    IsBoxCollapse (smashCircle κ) ∞ where
  surjective y := by
    obtain ⟨y, z, rfl⟩ : ∃ x z, sphereSmash n 1 (x, z) = y := by
      induction y using OnePoint.rec with
      | infty => exact ⟨∞, ∞, rfl⟩
      | coe a => exact ⟨_, _, (sphereSmash_eq_coe_iff _ _ a).2 ⟨rfl, rfl⟩⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := h.surjective y
    obtain ⟨t, rfl⟩ := circleCoord_surjective z
    have e1 : Fin.init (Fin.snoc s t : Fin (k + 1) → I) = s := Fin.init_snoc (α := fun _ => I) t s
    have e2 : (Fin.snoc s t : Fin (k + 1) → I) (Fin.last k) = t :=
      Fin.snoc_last (α := fun _ => I) t s
    exact ⟨(x, Fin.snoc s t), congrArg (sphereSmash n 1) (Prod.ext (congrArg (fun s => κ (x, s)) e1)
      (congrArg circleCoord.1 e2))⟩
  eq_or_eq p p' e := by
    rcases eq_or_ne (EtaEssential.smashCircle κ p) ∞ with h0 | h0
    · exact Or.inr h0
    obtain ⟨a, ha⟩ := ne_infty_iff_exists.1 h0
    obtain ⟨h1, h2⟩ := (sphereSmash_eq_coe_iff _ _ a).1 ha.symm
    obtain ⟨h3, h4⟩ := (sphereSmash_eq_coe_iff _ _ a).1 (e.symm.trans ha.symm)
    have h5 := (h.eq_or_eq _ _ (h1.trans h3.symm)).resolve_right (h1 ▸ coe_ne_infty _)
    have h6 := (eq_of_circleCoord_eq (h2.trans h4.symm)).resolve_right (h2 ▸ coe_ne_infty _)
    refine Or.inl (Prod.ext (Prod.mk.inj h5).1 ?_)
    rw [← Fin.snoc_init_self p.2, ← Fin.snoc_init_self p'.2, h6, (Prod.mk.inj h5).2]
  eq_iff p := by
    refine (sphereSmash_eq_infty_iff _ _).trans ?_
    rw [h.eq_iff, circleCoord_eq_infty_iff, or_assoc, Fin.exists_fin_succ']
    rfl

/-- The stabilisation of a cube in a sphere. -/
def sphereStabilization {d e : ℕ} (p : GenLoop (Fin d) (sphere e) ∞) :
    GenLoop (Fin (d + 1)) (sphere (e + 1)) ∞ :=
  stabilizationLoop (Y := sphere) (fun _ => ∞) (fun n x t => sphereSmash n 1 (x, t))
    (fun n => Continuous.continuousGeneratedBy (sphereSmash n 1).continuous) (fun _ _ => rfl)
    (fun _ x => by cases x <;> rfl) p

/-- The class of a cube at a stage of the first stable stem. -/
def stageClass {j : ℕ} (p : GenLoop (Fin (1 + j + 2)) (sphere (0 + j + 2)) ∞) :
    (stableStemLevels 1).obj j :=
  Additive.ofMul (⟦p⟧ : HomotopyGroup (Fin (1 + j + 2)) (sphere (0 + j + 2)) ∞)

/-- The maps between the stages are the stabilisations. -/
theorem map_stageClass {j : ℕ} (p : GenLoop (Fin (1 + j + 2)) (sphere (0 + j + 2)) ∞) :
    (stableStemLevels 1).map (homOfLE (Nat.le_succ j)) (stageClass p) =
      stageClass (j := j + 1) (sphereStabilization p) := by
  unfold stableStemLevels naiveLevelsOf
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

/-- **The later stages.** -/
theorem exists_stage (p : GenLoop (Fin 3) (sphere 2) ∞) (j : ℕ) :
    ∃ (m : C((Fin 3 → I) × (Fin j → I), Fin (1 + j + 2) → I))
      (κ : C(sphere 2 × (Fin j → I), sphere (0 + j + 2)))
      (q : GenLoop (Fin (1 + j + 2)) (sphere (0 + j + 2)) ∞),
      (stableStemLevels 1).map (homOfLE (Nat.zero_le j)) (stageClass (j := 0) p) = stageClass q ∧
        IsBoxCollapse κ ∞ ∧ (∀ t s, q (m (t, s)) = κ (p t, s)) ∧
          ∀ t s, t ∈ Cube.boundary (Fin 3) ∨ s ∈ Cube.boundary (Fin j) →
            m (t, s) ∈ Cube.boundary (Fin (1 + j + 2)) := by
  induction j with
  | zero =>
    exact ⟨⟨Prod.fst, continuous_fst⟩, ⟨Prod.fst, continuous_fst⟩, p,
      Functor.map_id_apply (stableStemLevels 1) 0 _, ⟨fun x => ⟨(x, fun i => i.elim0), rfl⟩,
        fun p p' e => Or.inl (Prod.ext e (Subsingleton.elim _ _)),
        fun p => (or_iff_left fun ⟨i, _⟩ => i.elim0).symm⟩, fun _ _ => rfl,
      fun t s h => h.resolve_right fun ⟨i, _⟩ => i.elim0⟩
  | succ j ih =>
    obtain ⟨m, κ, q, h1, h2, h3, h4⟩ := ih
    have hi : Continuous fun ts : (Fin 3 → I) × (Fin (j + 1) → I) => (Fin.init ts.2 : Fin j → I) :=
      continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd
    let m' : C((Fin 3 → I) × (Fin (j + 1) → I), Fin (1 + j + 2 + 1) → I) :=
      ⟨fun ts => Fin.snoc (m (ts.1, Fin.init ts.2)) (ts.2 (Fin.last j)),
        Continuous.finSnoc (A := fun _ => I) (m.continuous.comp (continuous_fst.prodMk hi))
          ((continuous_apply _).comp continuous_snd)⟩
    have e1 (t s) : Fin.init (m' (t, s)) = m (t, Fin.init s) := Fin.init_snoc (α := fun _ => I) _ _
    have e2 (t s) : m' (t, s) (Fin.last _) = s (Fin.last j) := Fin.snoc_last (α := fun _ => I) _ _
    refine ⟨m', smashCircle κ, sphereStabilization q, ?_, h2.smashCircle, fun t s => ?_,
      fun t s h => ?_⟩
    · rw [← homOfLE_comp (Nat.zero_le j) (Nat.le_succ j), Functor.map_comp_apply, h1,
        map_stageClass]
    · change sphereSmash _ 1 (q (Fin.init (m' (t, s))), circleCoord.1 (m' (t, s) (Fin.last _))) =
        sphereSmash _ 1 (κ (p t, Fin.init s), circleCoord.1 (s (Fin.last j)))
      rw [e1, e2, h3]
    · have h5 (h : t ∈ Cube.boundary (Fin 3) ∨ Fin.init s ∈ Cube.boundary (Fin j)) :
          m' (t, s) ∈ Cube.boundary _ := by
        obtain ⟨i, hi⟩ := h4 t (Fin.init s) h
        exact ⟨i.castSucc, hi.imp (congrFun (e1 t s) i).trans (congrFun (e1 t s) i).trans⟩
      rcases h with h | ⟨i, hi⟩
      · exact h5 (Or.inl h)
      · induction i using Fin.lastCases with
        | last => exact ⟨Fin.last _, hi.imp (e2 t s).trans (e2 t s).trans⟩
        | cast i => exact h5 (Or.inr ⟨i, hi⟩)

/-- A collapse composed with a homeomorphism. -/
theorem IsBoxCollapse.comp_onePointCongr {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} {κ : OnePoint X × (Fin k → I) → T} {pt : T} (h : IsBoxCollapse κ pt) (e : Y ≃ₜ X) :
    IsBoxCollapse (fun p : OnePoint Y × (Fin k → I) => κ (e.onePointCongr p.1, p.2)) pt where
  surjective y := by
    obtain ⟨⟨x, s⟩, rfl⟩ := h.surjective y
    exact ⟨(e.onePointCongr.symm x, s),
      congrArg (fun x => κ (x, s)) (e.onePointCongr.apply_symm_apply x)⟩
  eq_or_eq p p' e' := (h.eq_or_eq _ _ e').imp_left fun h => Prod.ext
    (e.onePointCongr.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  eq_iff p := (h.eq_iff _).trans (or_congr_left (by
    obtain ⟨y, s⟩ := p
    induction y using OnePoint.rec with
    | infty => exact iff_of_true rfl rfl
    | coe y => exact iff_of_false (coe_ne_infty _) (coe_ne_infty _)))

/-- **The Hopf map is not stably trivial.** -/
theorem eta_ne_zero : stableStem.eta ≠ 0 := by
  intro h0
  let φ := hopfDomainHomeomorph 1 Complex.coordHomeomorph
  let c : C(Fin 3 → I, OnePoint (EuclideanSpace ℝ (Fin 1) × ℂ)) :=
    (φ.onePointCongr : C(sphere 3, _)).comp (fundamentalLoop 3).1
  let p : GenLoop (Fin 3) (sphere 2) ∞ :=
    ⟨(Complex.coordHomeomorph.symm.onePointCongr : C(OnePoint ℂ, sphere 2)).comp
      (Complex.hopfMap.comp c), fun t ht => by
        have h : c t = ∞ := congrArg φ.onePointCongr ((fundamentalLoop 3).2 t ht)
        exact congrArg (fun x => Complex.coordHomeomorph.symm.onePointCongr (Complex.hopfMap x)) h⟩
  have h1 : colimit.ι (stableStemLevels 1) 0 (stageClass (j := 0) p) =
      colimit.ι (stableStemLevels 1) 0 0 := by
    rw [map_zero]
    exact h0
  obtain ⟨j, f, g, h2⟩ := Concrete.colimit_exists_of_rep_eq _ _ _ h1
  rw [map_zero] at h2
  obtain ⟨m, κ, q, h3, h4, h5, h6⟩ := exists_stage p j
  obtain ⟨H⟩ : GenLoop.Homotopic q GenLoop.const := Quotient.exact
    (show (⟦q⟧ : HomotopyGroup (Fin (1 + j + 2)) _ _) = ⟦GenLoop.const⟧ from h3.symm.trans h2)
  have hH (r : I) (t s) (h : t ∈ Cube.boundary (Fin 3) ∨ s ∈ Cube.boundary (Fin j)) :
      H (r, m (t, s)) = ∞ := (H.eq_fst r (h6 t s h)).trans (q.2 _ (h6 t s h))
  have hc (t) : c t = φ.onePointCongr (cubeToSphere 2 t) :=
    congrArg φ.onePointCongr (fundamentalLoop_succ_apply 2 t)
  refine false_of_nullHomotopy (c := c) (κ := κ.comp
    ((Complex.coordHomeomorph.symm.onePointCongr : C(OnePoint ℂ, sphere 2)).prodMap (.id _)))
    (h4.comp_onePointCongr Complex.coordHomeomorph.symm) ?_ ?_
    (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap m)) (fun t s => ?_) (fun t s => ?_)
    (fun r t s h => ?_) fun r t s i hi => hH r t s (Or.inr ⟨i, hi⟩)
  · intro w
    obtain ⟨t, ht⟩ := (isQuotientMap_cubeToSphere 2).surjective (φ.onePointCongr.symm w)
    exact ⟨t, (hc t).trans ((congrArg φ.onePointCongr ht).trans
      (φ.onePointCongr.apply_symm_apply w))⟩
  · intro t t' h
    have h7 := φ.onePointCongr.injective ((hc t).symm.trans (h.trans (hc t')))
    exact (eq_or_mem_boundary h7).imp_right fun h => (hc t).trans
      (congrArg φ.onePointCongr ((cubeToSphere_eq_infty_iff 2 t).2 h.1))
  · exact (H.apply_zero _).trans (h5 t s)
  · exact H.apply_one _
  · exact hH r t s (Or.inl ((cubeToSphere_eq_infty_iff 2 t).1
      (φ.onePointCongr.injective ((hc t).symm.trans h))))

end ComplementaryLemmas.EtaEssential
