import Canon.AlgebraicTopology.Spectrum.OmegaSpectrification

universe u

noncomputable section

namespace Prespectrum

open CategoryTheory Topology unitInterval

/-- The adjoint structure map is `y ↦ (s ↦ σ(s, y))`. -/
theorem structAdjoint_apply (E : Prespectrum.{u}) (n : ℕ) (y : E.space n) (s : I) :
    E.structAdjoint n y s = E.structMap n (s, y) :=
  rfl

/-- The identity is a weak equivalence. -/
theorem isWeakEquivalenceMap_id (Z : Type u) [TopologicalSpace Z] :
    IsWeakEquivalenceMap (ContinuousMap.id Z) :=
  ⟨⟨fun a b h => Quotient.inductionOn₂ a b (fun _ _ h => h) h,
      fun b => ⟨b, Quotient.inductionOn b fun _ => rfl⟩⟩,
    fun _ _ => ⟨fun a b h => Quotient.inductionOn₂ a b (fun _ _ h => h) h,
      fun b => ⟨b, Quotient.inductionOn b fun _ => rfl⟩⟩⟩

/-- The two-point prespectrum is not an `Ω`-spectrum: its two points of `E_0` lie in different
path components, with the same adjoint loop. -/
theorem twoPoint_not_isOmegaSpectrum :
    ¬ (⟨fun _ => Bool, fun _ => false, fun _ => ContinuousMap.const _ false,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ : Prespectrum.{0}).IsOmegaSpectrum := by
  intro h
  have e : (Quotient.mk _ true : ZerothHomotopy Bool) = Quotient.mk _ false :=
    (h 0).1.1 (congrArg (Quotient.mk _) rfl)
  obtain ⟨γ⟩ := Quotient.exact e
  have key := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  rw [γ.source, γ.target] at key
  exact Bool.noConfusion key

/-- The two-point prespectrum is levelwise CW. -/
theorem twoPoint_isLevelwiseCW :
    (⟨fun _ => Bool, fun _ => false, fun _ => ContinuousMap.const _ false,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ : Prespectrum.{0}).IsLevelwiseCW :=
  fun _ => ⟨inferInstance, ⟨inferInstance⟩⟩

/-- `telescopeInsert` puts `s` at the coordinate `n`. -/
theorem telescopeInsert_self {n m : ℕ} (s : I) (t : TelescopeCoord (n + 1) m → I) (h : n < m) :
    telescopeInsert s t ⟨n, le_rfl, h⟩ = s :=
  dif_pos rfl

/-- `telescopeEval` evaluates the coordinate `n` at `s`. -/
theorem telescopeEval_apply {n m : ℕ} {Z : Type u} [TopologicalSpace Z] {z : Z} (s : I)
    (δ : GenLoop (TelescopeCoord n m) Z z) (t : TelescopeCoord (n + 1) m → I) :
    telescopeEval s δ t = δ (telescopeInsert s t) :=
  rfl

/-- The bonding map of the telescope is `σ(t_m, γ(-))`. -/
theorem telescopeSuspend_apply (E : Prespectrum.{u}) {n m : ℕ} (h : n ≤ m)
    (γ : GenLoop (TelescopeCoord n m) (E.space m) (E.base m)) (t : TelescopeCoord n (m + 1) → I) :
    E.telescopeSuspend h γ t = E.structMap m (t ⟨m, h, m.lt_succ_self⟩,
      γ fun i => t ⟨i.1, i.2.1, i.2.2.trans m.lt_succ_self⟩) :=
  rfl

/-- The end `1` of the cylinder of `(m, γ)` is the start `0` of the cylinder of `(m + 1, σγ)`. -/
theorem mappingTelescope_end_eq_next (E : Prespectrum.{u}) (n : ℕ) (a : E.TelescopeStage n) :
    (Quot.mk _ (a, 1) : E.omegaSpectrification.space n) = Quot.mk _ (E.telescopeNext a, 0) :=
  Quot.sound (Or.inl ⟨rfl, rfl⟩)

/-- The basepoint of `(LE)_n` is the start of the cylinder of the constant stage `m = n`. -/
theorem omegaSpectrification_base_eq (E : Prespectrum.{u}) (n : ℕ) :
    E.omegaSpectrification.base n = Quot.mk _ (E.telescopeBase n, 0) :=
  rfl

/-- The structure map of `LE` evaluates the coordinate `n` of the bonded stage at `s`,
cylinder-wise. -/
theorem omegaSpectrification_structMap_mk (E : Prespectrum.{u}) (n : ℕ) (s : I)
    (a : E.TelescopeStage n × I) : E.omegaSpectrification.structMap n (s, Quot.mk _ a) =
      Quot.mk _ (E.telescopeShift s a.1, a.2) :=
  rfl

/-- `L` on maps is postcomposition on stages. -/
theorem omegaSpectrificationFunctor_map_mk {E F : Prespectrum.{u}} (f : E ⟶ F) (n : ℕ)
    (a : E.TelescopeStage n × I) : (omegaSpectrificationFunctor.map f).app n (Quot.mk _ a) =
      Quot.mk _ (telescopeStageMap f a.1, a.2) :=
  rfl

/-- The unit `E → LE` separates two points of `E_0` that the structure map identifies: the
telescope keeps the cylinder `[(0, x), t]`, `t < 1`, apart from the basepoint. -/
theorem toOmegaSpectrification_separates :
    ∃ (E : Prespectrum.{0}) (x y : E.space 0),
      (∀ s, E.structMap 0 (s, x) = E.structMap 0 (s, y)) ∧
        E.toOmegaSpectrification.app 0 x ≠ E.toOmegaSpectrification.app 0 y := by
  let E : Prespectrum.{0} := ⟨fun _ => Bool, fun _ => false, fun _ => ContinuousMap.const _ false,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨E, true, false, fun _ => rfl, fun h => ?_⟩
  let f : E.TelescopeStage 0 × I → Prop := fun a =>
    a.1.1.1 = 0 ∧ a.2 ≠ 1 ∧ a.1.2.1 (fun _ => 0) = true
  have hf : ∀ a b, E.mappingTelescopeRel 0 a b → f a = f b := by
    rintro ⟨a, t⟩ b (⟨ht, rfl⟩ | ⟨ha, rfl⟩)
    · refine propext ⟨fun h' => absurd ht h'.2.1, fun h' => absurd h'.1 (Nat.succ_ne_zero _)⟩
    · refine propext ⟨fun h' => ?_, fun h' => (Bool.false_ne_true h'.2.2).elim⟩
      have h3 := h'.2.2
      change a.2.1 (fun _ => 0) = true at h3
      rw [ha] at h3
      exact (Bool.false_ne_true h3).elim
  have hT : Quot.lift f hf (E.toOmegaSpectrification.app 0 true) :=
    And.intro rfl (And.intro zero_ne_one rfl)
  rw [h] at hT
  have h3 : 0 = 0 ∧ (0 : I) ≠ 1 ∧ false = true := hT
  exact Bool.false_ne_true h3.2.2

end Prespectrum
