/-
Maps of a complex of commutators into spaces of paths.
-/
import Canon.Lemmas.ComplementaryLemmas.PlusConstruction.CommutatorComplex
import Canon.Lemmas.Topology.LoopSpaceComponents

/-!
# Maps into spaces of paths

Following a path by a fixed path and its reverse is homotopic to the identity
(`ComplementaryLemmas.appendPath_comp_appendPath_symm`), so spaces of paths are homotopy equivalent to loop
spaces, in which loops commute.  Therefore every map of a complex of commutators into a space of
paths with fixed ends is null-homotopic (`ComplementaryLemmas.CommutatorComplex.nullhomotopic_path`).
-/

open scoped unitInterval
open Set

namespace ComplementaryLemmas

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Following all paths with given ends by a fixed path. -/
noncomputable def appendPath {w : X} (γ : Path y w) : C(Path x y, Path x w) where
  toFun δ := δ.trans γ
  continuous_toFun := Path.continuous_trans.comp (continuous_id.prodMk continuous_const)

/-- The value of a path followed by the reverse of a path and by that path. -/
theorem trans_symm_trans_apply (δ : Path x y) {w : X} (γ : Path w y) (s : I) :
    ((δ.trans γ.symm).trans γ) s = if (s : ℝ) ≤ 1 / 4 then δ.extend (4 * s) else
      γ.extend (max 0 (max (2 - 4 * (s : ℝ)) (2 * s - 1))) := by
  rw [← ((δ.trans γ.symm).trans γ).extend_extends']
  split_ifs with h
  · rw [Path.extend_trans_of_le_half _ _ (by linarith),
      Path.extend_trans_of_le_half _ _ (by linarith)]
    ring_nf
  · rcases le_total (s : ℝ) (1 / 2) with h' | h'
    · rw [Path.extend_trans_of_le_half _ _ h', Path.extend_trans_of_half_le _ _ (by linarith),
        Path.extend_symm_apply, max_eq_left (a := 2 - 4 * (s : ℝ)) (by linarith),
        max_eq_right (by linarith)]
      ring_nf
    · rw [Path.extend_trans_of_half_le _ _ h', max_eq_right (b := 2 * (s : ℝ) - 1) (by linarith),
        max_eq_right (by linarith)]

/-- Following by the reverse of a path and by that path is homotopic to the identity. -/
theorem appendPath_comp_appendPath_symm {w : X} (γ : Path w y) :
    ((appendPath (x := x) γ).comp (appendPath γ.symm)).Homotopic (ContinuousMap.id _) := by
  let K : I × Path x y → Path x y := fun p =>
    { toFun := fun s => if (s : ℝ) ≤ 1 / 4 then p.2.extend (4 * s) else
        γ.extend (max p.1 (max (2 - 4 * (s : ℝ)) (2 * s - 1)))
      continuous_toFun := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_
        intro s hs
        rw [hs, Path.extend_of_one_le _ (by norm_num), Path.extend_of_one_le _]
        exact le_max_of_le_right (le_max_of_le_left (by norm_num))
      source' := by simp
      target' := by
        rw [if_neg (by norm_num), Path.extend_of_one_le _]
        exact le_max_of_le_right (le_max_of_le_right (by norm_num)) }
  have hev : ∀ {T : Type _} [TopologicalSpace T] {g : T → Path x y} {t : T → ℝ}, Continuous g →
      Continuous t → Continuous fun q => (g q).extend (t q) := fun hg ht =>
    Continuous.pathExtend (continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)) ht
  have hK : Continuous K := Path.continuous_uncurry_iff.1 <| by
    refine Continuous.if_le (hev (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
      (by fun_prop) fun q hq => ?_
    rw [hq, Path.extend_of_one_le _ (by norm_num), Path.extend_of_one_le _]
    exact le_max_of_le_right (le_max_of_le_left (by norm_num))
  let L : I × Path x y → Path x y := fun p =>
    { toFun := fun s => p.2.extend ((4 - 3 * (p.1 : ℝ)) * s)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := Path.extend_of_one_le _ (by
        have := p.1.2.2
        simp only [Icc.coe_one]
        linarith) }
  have hL : Continuous L := Path.continuous_uncurry_iff.1 (hev (by fun_prop) (by fun_prop))
  refine ContinuousMap.Homotopic.trans (g := ⟨fun δ => L (0, δ), by fun_prop⟩)
    ⟨⟨⟨K, hK⟩, fun δ => ?_, fun δ => ?_⟩⟩ ⟨⟨⟨L, hL⟩, fun δ => rfl, fun δ => ?_⟩⟩
  · ext s
    exact (trans_symm_trans_apply δ γ s).symm
  · ext s
    change (if (s : ℝ) ≤ 1 / 4 then _ else _) = δ.extend _
    split_ifs with h
    · simp
    · refine (Path.extend_of_one_le _ (le_max_left _ _)).trans (Path.extend_of_one_le _ ?_).symm
      simp only [Icc.coe_zero]
      linarith
  · ext s
    change δ.extend ((4 - 3 * ((1 : I) : ℝ)) * s) = δ s
    rw [← δ.extend_extends']
    norm_num

/-- A class followed by its reverse cancels. -/
theorem quotient_trans_symm_trans {a c d : X} (p : Path.Homotopic.Quotient a c)
    (q : Path.Homotopic.Quotient a d) : p.trans (p.symm.trans q) = q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- Commuting of loops is carried along a path. -/
theorem quotient_trans_comm_of_path {a c : X} (p : Path.Homotopic.Quotient a c)
    (h : ∀ q r : Path.Homotopic.Quotient c c, q.trans r = r.trans q)
    (q r : Path.Homotopic.Quotient a a) : q.trans r = r.trans q := by
  have hq : ∀ q r : Path.Homotopic.Quotient a a, q.trans r =
      (p.trans ((p.symm.trans (q.trans p)).trans (p.symm.trans (r.trans p)))).trans p.symm := by
    intro q r
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, quotient_trans_symm_trans]
  rw [hq, h, ← hq]

/-- Loops in a loop space commute. -/
theorem quotient_trans_comm_loops (α : Path x x) (h : α.Homotopic (Path.refl x))
    (q r : Path.Homotopic.Quotient α α) : q.trans r = r.trans q := by
  obtain ⟨Γ⟩ := (Path.joined_iff_homotopic _ _).2 h
  exact quotient_trans_comm_of_path (.mk Γ)
    (Path.Homotopic.Quotient.trans_comm_of_hSpace (Y := Path x x)) q r

namespace CommutatorComplex

variable {ι : Type*} {a b : ι → ι}

/-- The loops of the complex are commutators. -/
theorem mk_loop (i₀ i : ι) : Path.Homotopic.Quotient.mk (loop a b i₀ i) =
    ((Path.Homotopic.Quotient.mk (loop a b i₀ (a i))).trans (.mk (loop a b i₀ (b i)))).trans
      ((Path.Homotopic.Quotient.mk (loop a b i₀ (a i))).symm.trans
        (Path.Homotopic.Quotient.mk (loop a b i₀ (b i))).symm) :=
  Path.Homotopic.Quotient.eq.2 ((Path.joined_iff_homotopic _ _).1 ⟨square a b i₀ i⟩)

/-- A map into a space whose loops commute is null-homotopic. -/
theorem nullhomotopic_of_comm (f : C(CommutatorComplex a b, X)) (i₀ : ι)
    (h : ∀ q r : Path.Homotopic.Quotient (f (mk a b i₀ 0 0)) (f (mk a b i₀ 0 0)),
      q.trans r = r.trans q) : f.Nullhomotopic := by
  refine nullhomotopic_of_loop f i₀ fun i => ?_
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_map, mk_loop]
  have hs : ∀ p : Path.Homotopic.Quotient (mk a b i₀ 0 0) (mk a b i₀ 0 0),
      p.symm.map f = (p.map f).symm := fun p => by
    induction p using Path.Homotopic.Quotient.ind with | _ p => rfl
  rw [Path.Homotopic.Quotient.map_trans', Path.Homotopic.Quotient.map_trans',
    Path.Homotopic.Quotient.map_trans', hs, hs, h (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.trans_assoc, quotient_trans_symm_trans,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl]

/-- **Maps into a space of paths are null-homotopic.** -/
theorem nullhomotopic_path [Nonempty ι] (f : C(CommutatorComplex a b, Path x y)) :
    f.Nullhomotopic := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let γ : Path x y := f (mk a b i₀ 0 0)
  have h : ((appendPath γ.symm).comp f).Nullhomotopic :=
    nullhomotopic_of_comm _ i₀ (quotient_trans_comm_loops _ (Path.Homotopic.trans_symm γ))
  obtain ⟨δ, hδ⟩ := h
  refine ⟨appendPath γ δ, ?_⟩
  exact ((appendPath_comp_appendPath_symm γ).symm.comp (.refl f)).trans
    ((ContinuousMap.Homotopic.refl (appendPath γ)).comp hδ)

end CommutatorComplex

end ComplementaryLemmas
