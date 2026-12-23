/-
The derivatives in time of a solution of the flow equation from its derivatives along the frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientJets
import Canon.InstantonFloer.Closed.Proofs.Trajectory.GradientTimeJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.JetBounds
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TemporalGauge.JetBound
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity

/-!
# The jets in time of a solution

Where a path of connections solves the flow equation, its derivative in time is the star of its
curvature and the gradient.  So a derivative of order `j + 1` in time is bounded, in every order
along the frame, by those up to the order `j`: for the curvature by the rule of Leibniz, for the
gradient by the bound of its derivatives in time along a path.

## Main results

* `FarTopology.InstantonClosed.exists_norm_timeWord_starCurvature_le`: the curvature.
* `FarTopology.InstantonClosed.exists_norm_velocityIterate_le`: the derivatives of all orders at a
  time from the norms of all orders of the slice.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The iterated derivatives in time of a family are those at the points. -/
theorem iterate_familyTimeDeriv_apply (F : ℝ → M → ℍ[ℝ]) (j : ℕ) (t : ℝ) (x : M) :
    familyTimeDeriv^[j] F t x = _root_.iteratedDeriv j (fun s => F s x) t := by
  induction j generalizing t with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, familyTimeDeriv]
    simp only [ih]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The iterated velocities of a path are the derivatives in time of its components. -/
theorem iterate_formVelocity_apply (A : ℝ → Form M) (j : ℕ) (t : ℝ) (a : Fin 3) :
    formVelocity^[j] A t a = familyTimeDeriv^[j] (fun s => A s a) t := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    funext x
    show deriv (fun s => formVelocity^[j] A s a x) t = _
    simp only [ih]
    rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The iterated derivatives in time add. -/
theorem iterate_familyTimeDeriv_add {F G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F)
    (hG : IsSmoothFamily G) (j : ℕ) (t : ℝ) :
    familyTimeDeriv^[j] (fun t x => F t x + G t x) t =
      familyTimeDeriv^[j] F t + familyTimeDeriv^[j] G t := by
  funext x
  rw [Pi.add_apply, iterate_familyTimeDeriv_apply, iterate_familyTimeDeriv_apply,
    iterate_familyTimeDeriv_apply]
  exact iteratedDeriv_fun_add ((contDiff_time hF x).contDiffAt.of_le (by exact_mod_cast le_top))
    ((contDiff_time hG x).contDiffAt.of_le (by exact_mod_cast le_top))

/-- The derivatives along a word of a product at a point. -/
theorem norm_iteratedDeriv_word_mul_le {n : ℕ} {R S : ℝ} {x : M} : ∀ {f g : M → ℍ[ℝ]},
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
      (∀ v : List (Fin 3), v.length ≤ n → ‖e.iteratedDeriv v f x‖ ≤ R) →
      (∀ v : List (Fin 3), v.length ≤ n → ‖e.iteratedDeriv v g x‖ ≤ S) →
      ∀ v : List (Fin 3), v.length ≤ n →
        ‖e.iteratedDeriv v (fun y => f y * g y) x‖ ≤ 2 ^ n * (R * S) := by
  induction n with
  | zero =>
    intro f g _ _ hf hg v hv
    obtain rfl : v = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hv)
    rw [pow_zero, one_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul (hf [] le_rfl) (hg [] le_rfl) (norm_nonneg _)
      ((norm_nonneg _).trans (hf [] le_rfl)))
  | succ n ih =>
    intro f g hfs hgs hf hg v hv
    have hR : 0 ≤ R := (norm_nonneg _).trans (hf [] (Nat.zero_le _))
    have hS : 0 ≤ S := (norm_nonneg _).trans (hg [] (Nat.zero_le _))
    have hRS : 0 ≤ 2 ^ n * (R * S) := by positivity
    rcases List.eq_nil_or_concat' v with rfl | ⟨u, i, rfl⟩
    · refine (ih hfs hgs (fun v hv => hf v (by omega)) (fun v hv => hg v (by omega)) []
        (Nat.zero_le _)).trans ?_
      rw [pow_succ]
      linarith
    have hu : u.length ≤ n := by simpa using hv
    have hi : ∀ {h : M → ℍ[ℝ]} {T : ℝ},
        (∀ v : List (Fin 3), v.length ≤ n + 1 → ‖e.iteratedDeriv v h x‖ ≤ T) →
          ∀ v : List (Fin 3), v.length ≤ n → ‖e.iteratedDeriv v (e.deriv i h) x‖ ≤ T :=
      fun {h T} hh v hv => by
      rw [← iteratedDeriv_append_singleton]
      exact hh _ (by simpa using hv)
    have hfi := e.contMDiff_deriv i hfs
    have hgi := e.contMDiff_deriv i hgs
    have hd : e.deriv i (fun y => f y * g y) =
        fun y => f y * e.deriv i g y + e.deriv i f y * g y := funext fun y =>
      e.deriv_fun_mul i (hfs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))
    rw [iteratedDeriv_append_singleton, hd, congrFun (iteratedDeriv_add e u
      (contMDiff_mul_quaternion hfs hgi) (contMDiff_mul_quaternion hfi hgs)) x]
    refine (norm_add_le _ _).trans ?_
    rw [pow_succ]
    linarith [ih hfs hgi (fun v hv => hf v (by omega)) (hi hg) u hu,
      ih hfi hgs (hi hf) (fun v hv => hg v (by omega)) u hu]

/-- **The rule of Leibniz** for the derivatives in time and along words of a product at a point. -/
theorem norm_timeWord_mul_le {n j : ℕ} {R S t : ℝ} {x : M} : ∀ {F G : ℝ → M → ℍ[ℝ]},
    IsSmoothFamily F → IsSmoothFamily G →
      (∀ i ≤ j, ∀ v : List (Fin 3), v.length ≤ n →
        ‖e.iteratedDeriv v (familyTimeDeriv^[i] F t) x‖ ≤ R) →
      (∀ i ≤ j, ∀ v : List (Fin 3), v.length ≤ n →
        ‖e.iteratedDeriv v (familyTimeDeriv^[i] G t) x‖ ≤ S) →
      ∀ v : List (Fin 3), v.length ≤ n →
        ‖e.iteratedDeriv v (familyTimeDeriv^[j] (fun s y => F s y * G s y) t) x‖ ≤
          2 ^ j * (2 ^ n * (R * S)) := by
  induction j with
  | zero =>
    intro F G hFs hGs hF hG v hv
    rw [pow_zero, one_mul]
    exact norm_iteratedDeriv_word_mul_le (contMDiff_slice hFs t) (contMDiff_slice hGs t)
      (fun v hv => hF 0 le_rfl v hv) (fun v hv => hG 0 le_rfl v hv) v hv
  | succ j ih =>
    intro F G hFs hGs hF hG v hv
    have hF' := isSmoothFamily_familyTimeDeriv hFs
    have hG' := isSmoothFamily_familyTimeDeriv hGs
    have h1 := isSmoothFamily_iterate_familyTimeDeriv (isSmoothFamily_mul hF' hGs) j
    have h2 := isSmoothFamily_iterate_familyTimeDeriv (isSmoothFamily_mul hFs hG') j
    rw [Function.iterate_succ_apply, familyTimeDeriv_mul hFs hGs,
      iterate_familyTimeDeriv_add (isSmoothFamily_mul hF' hGs) (isSmoothFamily_mul hFs hG'),
      iteratedDeriv_word_add v (contMDiff_slice h1 t) (contMDiff_slice h2 t)]
    refine (norm_add_le _ _).trans ?_
    rw [pow_succ]
    linarith [ih hF' hGs (fun i hi v hv => by
        rw [← Function.iterate_succ_apply]; exact hF _ (by omega) v hv)
      (fun i hi v hv => hG i (by omega) v hv) v hv,
      ih hFs hG' (fun i hi v hv => hF i (by omega) v hv) (fun i hi v hv => by
        rw [← Function.iterate_succ_apply]; exact hG _ (by omega) v hv) v hv]

variable [CompactSpace M]

/-- **The derivatives in time and along words of the curvature** of a path at a time, from those
of the path of one order more along the frame. -/
theorem exists_norm_timeWord_starCurvature_le (e : OrientedFrame o) (n j : ℕ) (R : ℝ) :
    ∃ C : ℝ, ∀ (B : ℝ → Form M), IsSmoothPath B → ∀ t : ℝ,
      (∀ i ≤ j, HasCBound e (n + 1) R (formVelocity^[i] B t)) →
      ∀ (a : Fin 3) (v : List (Fin 3)), v.length ≤ n → ∀ x,
        ‖e.iteratedDeriv v (formVelocity^[j] (fun s => starCurvature e (B s)) t a) x‖ ≤ C := by
  set c := fun (a k : Fin 3) (y : M) =>
    ((Manifold.structureFunction e.isFrame (a + 1) (a + 2) k y : ℝ) : ℍ[ℝ])
  have hc : ∀ a k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c a k) := fun a k => by
    have h := (Manifold.contMDiff_structureFunction e.isFrame (a + 1) (a + 2) k).smul
      (contMDiff_const (I := 𝓡 3) (I' := 𝓘(ℝ, ℍ[ℝ])) (c := (1 : ℍ[ℝ])))
    refine h.congr fun y => ?_
    simp [c, Algebra.smul_def]
  have hsum : ∀ a k, ∃ S : ℝ, 0 ≤ S ∧ ∀ v : List (Fin 3), v.length ≤ n → ∀ y,
      ‖e.iteratedDeriv v (c a k) y‖ ≤ S := fun a k => by
    choose D hD using fun v : List (Fin 3) =>
      (isCompact_univ (X := M)).exists_bound_of_continuousOn
        (e.contMDiff_iteratedDeriv v (hc a k)).continuous.continuousOn
    refine ⟨∑ v ∈ (List.finite_length_le (Fin 3) n).toFinset, |D v|,
      Finset.sum_nonneg fun v _ => abs_nonneg _, fun v hv y => ?_⟩
    exact ((hD v y trivial).trans (le_abs_self _)).trans (Finset.single_le_sum
      (f := fun v => |D v|) (fun v _ => abs_nonneg _) (by simpa using hv))
  choose S hS0 hS using hsum
  refine ⟨∑ a, (|R| + |R| + ∑ k, 2 ^ j * (2 ^ n * (S a k * |R|)) +
      (2 ^ j * (2 ^ n * (|R| * |R|)) + 2 ^ j * (2 ^ n * (|R| * |R|)))),
    fun B hB t hR a v hv x => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => add_nonneg (add_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => by have := hS0 a k; positivity)) (by positivity))
    (Finset.mem_univ a))
  have hR' : ∀ (b : Fin 3) (i : ℕ), i ≤ j → ∀ u : List (Fin 3), u.length ≤ n + 1 →
      ‖e.iteratedDeriv u (familyTimeDeriv^[i] (fun s => B s b) t) x‖ ≤ |R| := fun b i hi u hu => by
    rw [← iterate_formVelocity_apply]
    exact (hR i hi u hu b x).trans (le_abs_self R)
  rw [iterate_formVelocity_apply]
  -- the linear terms
  set L := fun (i b : Fin 3) s => e.deriv i (B s b)
  have hL : ∀ i b, IsSmoothFamily (L i b) := fun i b => contMDiff_deriv_family e (hB b) i
  have hLR : ∀ i b, ‖e.iteratedDeriv v (familyTimeDeriv^[j] (L i b) t) x‖ ≤ |R| := fun i b => by
    have h : familyTimeDeriv^[j] (L i b) t = e.deriv i (familyTimeDeriv^[j] (fun s => B s b) t) :=
      funext fun y => by
        rw [iterate_familyTimeDeriv_apply, ← iterate_formVelocity_apply]
        exact congrFun (iteratedDeriv_iteratedDeriv_velocity e hB [i] b y j) t
    rw [h, ← iteratedDeriv_append_singleton]
    exact hR' b j le_rfl _ (by simpa using hv)
  -- the coefficients
  set T := fun (k : Fin 3) (s : ℝ) (y : M) => c a k y * B s k y
  have hT : ∀ k, IsSmoothFamily (T k) := fun k =>
    isSmoothFamily_mul ((hc a k).comp contMDiff_snd) (hB k)
  have hTR : ∀ k, ‖e.iteratedDeriv v (familyTimeDeriv^[j] (T k) t) x‖ ≤
      2 ^ j * (2 ^ n * (S a k * |R|)) := fun k => by
    refine norm_timeWord_mul_le ((hc a k).comp contMDiff_snd) (hB k) (fun i _ u hu => ?_)
      (fun i hi u hu => hR' k i hi u (by omega)) v hv
    rcases i with _ | i
    · exact hS a k u hu x
    · have h : familyTimeDeriv^[i + 1] (fun (_ : ℝ) => c a k) t = 0 := funext fun y => by
        rw [iterate_familyTimeDeriv_apply]
        simp [iteratedDeriv_const]
      rw [h, show e.iteratedDeriv u (0 : M → ℍ[ℝ]) x = 0 by
        rw [show (0 : M → ℍ[ℝ]) = (0 : ℝ) • c a k by simp,
          e.iteratedDeriv_const_smul u _ (hc a k)]
        simp, norm_zero]
      exact hS0 a k
  -- the products
  set Q := fun (b d : Fin 3) (s : ℝ) (y : M) => B s b y * B s d y
  have hQ : ∀ b d, IsSmoothFamily (Q b d) := fun b d => isSmoothFamily_mul (hB b) (hB d)
  have hQR : ∀ b d, ‖e.iteratedDeriv v (familyTimeDeriv^[j] (Q b d) t) x‖ ≤
      2 ^ j * (2 ^ n * (|R| * |R|)) := fun b d =>
    norm_timeWord_mul_le (hB b) (hB d) (fun i hi u hu => hR' b i hi u (by omega))
      (fun i hi u hu => hR' d i hi u (by omega)) v hv
  -- the sum
  have hsm : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (familyTimeDeriv^[j] F t) := fun hF =>
    contMDiff_slice (isSmoothFamily_iterate_familyTimeDeriv hF j) t
  have heq : familyTimeDeriv^[j] (fun s => starCurvature e (B s) a) t =
      familyTimeDeriv^[j] (L (a + 1) (a + 2)) t - familyTimeDeriv^[j] (L (a + 2) (a + 1)) t -
        ∑ k, familyTimeDeriv^[j] (T k) t +
      (familyTimeDeriv^[j] (Q (a + 1) (a + 2)) t - familyTimeDeriv^[j] (Q (a + 2) (a + 1)) t) := by
    funext y
    have hj : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → ContDiffAt ℝ j (fun s => F s y) t :=
      fun hF => (contDiff_time hF y).contDiffAt.of_le (by exact_mod_cast le_top)
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, iterate_familyTimeDeriv_apply]
    rw [← iteratedDeriv_fun_sub (hj (hL _ _)) (hj (hL _ _)),
      ← iteratedDeriv_fun_sum (fun k _ => hj (hT k)),
      ← iteratedDeriv_fun_sub ((hj (hL _ _)).sub (hj (hL _ _)))
        (ContDiffAt.sum fun k _ => hj (hT k)),
      ← iteratedDeriv_fun_sub (hj (hQ _ _)) (hj (hQ _ _)),
      ← iteratedDeriv_fun_add (((hj (hL _ _)).sub (hj (hL _ _))).sub
        (ContDiffAt.sum fun k _ => hj (hT k))) ((hj (hQ _ _)).sub (hj (hQ _ _)))]
    refine congrArg (fun f => _root_.iteratedDeriv j f t) (funext fun s => ?_)
    simp only [starCurvature, L, T, Q, c, Ring.lie_def, Algebra.smul_def,
      Quaternion.algebraMap_def]
  have hsub : ∀ {f g : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g →
        ‖e.iteratedDeriv v (f - g) x‖ ≤ ‖e.iteratedDeriv v f x‖ + ‖e.iteratedDeriv v g x‖ :=
    fun {f g} hf hg => by
    have h := iteratedDeriv_word_add (e := e) v (f := f - g) (g := g) (hf.sub hg) hg x
    rw [sub_add_cancel] at h
    rw [eq_sub_of_add_eq h.symm]
    exact norm_sub_le _ _
  have hTs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (∑ k, familyTimeDeriv^[j] (T k) t) := by
    rw [Fin.sum_univ_three]
    exact ((hsm (hT 0)).add (hsm (hT 1))).add (hsm (hT 2))
  rw [heq]
  refine (le_of_eq (congrArg _ (iteratedDeriv_word_add v
    (((hsm (hL _ _)).sub (hsm (hL _ _))).sub hTs)
    ((hsm (hQ _ _)).sub (hsm (hQ _ _))) x))).trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
  · refine (hsub ((hsm (hL _ _)).sub (hsm (hL _ _))) hTs).trans (add_le_add ?_ ?_)
    · exact (hsub (hsm (hL _ _)) (hsm (hL _ _))).trans (add_le_add (hLR _ _) (hLR _ _))
    · have h := iteratedDeriv_word_sum (e := e) v (fun _ : Fin 3 => (1 : ℝ))
        (f := fun k => familyTimeDeriv^[j] (T k) t) (fun k => hsm (hT k)) x
      simp only [one_smul] at h
      rw [h]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hTR k)
  · exact (hsub (hsm (hQ _ _)) (hsm (hQ _ _))).trans (add_le_add (hQR _ _) (hQR _ _))

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  (P : PerturbationFamily e)

/-- **The derivatives of all orders in time and along the frame** of a solution at a time are
bounded by the norms of all orders of the slice at this time and the perturbation. -/
theorem exists_norm_velocityIterate_le (N : ℝ) (J : ℕ → ℝ) (j : ℕ) (w : List (Fin 3)) :
    ∃ C : ℝ, ∀ (π : P.Element), P.norm π ≤ N → ∀ B : ℝ → Form M, IsSmoothPath B →
      (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, formVelocity B t = vectorField P π (B t)) →
      (∀ m, formJet e m (B t₀) ≤ J m) →
        ∀ a x, ‖e.iteratedDeriv w (formVelocity^[j] B t₀ a) x‖ ≤ C := by
  suffices H : ∀ j n : ℕ, ∃ C : ℝ, ∀ (π : P.Element), P.norm π ≤ N → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t₀ : ℝ,
      (∀ᶠ t in 𝓝 t₀, formVelocity B t = vectorField P π (B t)) →
      (∀ m, formJet e m (B t₀) ≤ J m) →
        ∀ i ≤ j, HasCBound e n C (formVelocity^[i] B t₀) by
    obtain ⟨C, hC⟩ := H j w.length
    exact ⟨C, fun π hπ B hB hB' t₀ hflow hJ => hC π hπ B hB hB' t₀ hflow hJ j le_rfl w le_rfl⟩
  intro j
  induction j with
  | zero =>
    intro n
    obtain ⟨C, hC0, hC⟩ := Cylinder.exists_norm_foldr_le_jetNorm (V := ℍ[ℝ]) e.isFrame
      finrank_euclideanSpace_fin
    refine ⟨C * J (n + 2), fun π _ B _ hB' t₀ _ hJ i hi u hu a x => ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    exact (hC u (B t₀ a) (hB' t₀ a).1 x).trans (mul_le_mul_of_nonneg_left
      (((jetNorm_mono (by omega : u.length + 2 ≤ n + 2) _).trans
        (jetNorm_le_formJet _ _ a)).trans (hJ _)) hC0)
  | succ j ih =>
    intro n
    obtain ⟨R, hR⟩ := ih (n + 1)
    obtain ⟨C₁, hC₁⟩ := exists_norm_timeWord_starCurvature_le e n j R
    choose C₂ hC₂0 hC₂ using fun v : List (Fin 3) =>
      exists_norm_iteratedDeriv_gradient_time_le P v j R
    set W := (List.finite_length_le (Fin 3) n).toFinset
    refine ⟨|R| + (|C₁| + (∑ v ∈ W, C₂ v) * |N|),
      fun π hπ B hB hB' t₀ hflow hJ i hi u hu a x => ?_⟩
    have hS : 0 ≤ ∑ v ∈ W, C₂ v := Finset.sum_nonneg fun v _ => hC₂0 v
    rcases Nat.lt_or_ge i (j + 1) with hlt | hge
    · exact ((hR π hπ B hB hB' t₀ hflow hJ i (Nat.le_of_lt_succ hlt) u (by omega) a x).trans
        (le_abs_self R)).trans (le_add_of_nonneg_right (by positivity))
    obtain rfl : i = j + 1 := le_antisymm hi hge
    have hall := hR π hπ B hB hB' t₀ hflow hJ
    set F := fun s => starCurvature e (B s)
    have hF : IsSmoothPath F := isSmoothPath_starCurvature e hB
    have hV := isSmoothPath_formVelocity hB
    set p := fun s => e.iteratedDeriv u (formVelocity B s a) x
    set q := fun s => e.iteratedDeriv u (F s a) x
    have hp : ContDiff ℝ ∞ p := contDiff_time (contMDiff_iteratedDeriv_family e (hV a) u) x
    have hq : ContDiff ℝ ∞ q := contDiff_time (contMDiff_iteratedDeriv_family e (hF a) u) x
    have hgrad : ∀ᶠ t in 𝓝 t₀, p t - q t = e.iteratedDeriv u (P.gradient π (B t) a) x :=
      hflow.mono fun t ht => by
      simp only [p, q, F, ht, vectorField, Pi.add_apply]
      rw [iteratedDeriv_word_add u (contMDiff_slice (hF a) t)
        ((P.isConnection_gradient π (hB' t)) a).1, add_sub_cancel_left]
    have h2 := hC₂ u π B hB hB' t₀ (fun k hk v hv => hall k hk v (by omega)) a x
      (fun t => p t - q t) (hp.sub hq) hgrad
    rw [iteratedDeriv_fun_sub (hp.contDiffAt.of_le (by exact_mod_cast le_top))
      (hq.contDiffAt.of_le (by exact_mod_cast le_top))] at h2
    simp only [p, q, iteratedDeriv_iteratedDeriv_velocity e hV, ← Function.iterate_succ_apply,
      iteratedDeriv_iteratedDeriv_velocity e hF] at h2
    have h1 := (hC₁ B hB t₀ hall a u hu x).trans (le_abs_self C₁)
    have h3 : C₂ u * P.norm π ≤ (∑ v ∈ W, C₂ v) * |N| :=
      (mul_le_mul_of_nonneg_left (hπ.trans (le_abs_self N)) (hC₂0 u)).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun v _ => hC₂0 v)
          (by simpa [W] using hu)) (abs_nonneg N))
    linarith [norm_le_norm_sub_add (e.iteratedDeriv u (formVelocity^[j + 1] B t₀ a) x)
      (e.iteratedDeriv u (formVelocity^[j] F t₀ a) x), abs_nonneg R]

end FarTopology.InstantonClosed
