import Canon.AlgebraicTopology.Quasicategory.Straightening
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.CWComplex.Classical.Basic

universe u

open CategoryTheory Topology unitInterval

noncomputable section

namespace Prespectrum

variable (E : Prespectrum.{u}) {F : Prespectrum.{u}}

/-- The adjoint structure map `E_n → ΩE_{n+1}`, `y ↦ (s ↦ σ(s, y))`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def structAdjoint (n : ℕ) : C(E.space n, Path (E.base (n + 1)) (E.base (n + 1))) where
  toFun y := ⟨⟨fun s => E.structMap n (s, y), by fun_prop⟩, E.structMap_zero n y,
    E.structMap_one n y⟩
  continuous_toFun := continuous_induced_rng.2 <|
    ContinuousMap.continuous_of_continuous_uncurry _
      ((E.structMap n).continuous.comp continuous_swap)

/-- A continuous map is a weak homotopy equivalence: a bijection on path components and on every
homotopy group `π_{k+1}` at every basepoint.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def IsWeakEquivalenceMap {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W)) :
    Prop :=
  Function.Bijective (Quotient.map f (fun _ _ h => h.map f.continuous) :
    ZerothHomotopy Z → ZerothHomotopy W) ∧ ∀ (k : ℕ) (z : Z), Function.Bijective
    (Quotient.map (fun γ : GenLoop (Fin (k + 1)) Z z => (⟨f.comp γ.1, fun y hy =>
      congrArg f (γ.2 y hy)⟩ : GenLoop (Fin (k + 1)) W (f z)))
      fun _ _ h => ContinuousMap.HomotopicRel.comp_continuousMap h f :
      HomotopyGroup (Fin (k + 1)) Z z → HomotopyGroup (Fin (k + 1)) W (f z))

/-- `E` is an `Ω`-spectrum: every adjoint structure map `E_n → ΩE_{n+1}` is a weak equivalence.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def IsOmegaSpectrum : Prop :=
  ∀ n, IsWeakEquivalenceMap (E.structAdjoint n)

/-- FH (6.9)'s condition on the source `X`: each `X_n` is a CW complex (Hausdorff, with a CW
structure on the whole space).
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, (6.9).
Catalogue: qt-def-derived-equivariant-mapping-space-map-g-x-y. -/
def IsLevelwiseCW : Prop :=
  ∀ n, T2Space (E.space n) ∧ Nonempty (CWComplex (Set.univ : Set (E.space n)))

/-- The loop coordinates `i` with `n ≤ i < m` of the stage `Ω^{m-n} E_m` of `(LE)_n`; the
coordinate `i` is the suspension coordinate that enters at level `i + 1`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
abbrev TelescopeCoord (n m : ℕ) : Type := {i : ℕ // n ≤ i ∧ i < m}

/-- `I^{[n+1, m)} → I^{[n, m)}`, putting `s` at the coordinate `n`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeInsert {n m : ℕ} (s : I) (t : TelescopeCoord (n + 1) m → I) :
    TelescopeCoord n m → I :=
  fun i => if h : i.1 = n then s else t ⟨i.1, Nat.lt_of_le_of_ne i.2.1 (Ne.symm h), i.2.2⟩

/-- Evaluation of the coordinate `n` at `s`: inserts the value `s` in coordinate `n`, sending a
generalized loop indexed by `TelescopeCoord n m` to one indexed by `TelescopeCoord (n + 1) m`.
See more: Freed–Hopkins, Reflection positivity and invertible topological phases, p. 41,
unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeEval {n m : ℕ} {Z : Type u} [TopologicalSpace Z] {z : Z} (s : I)
    (δ : GenLoop (TelescopeCoord n m) Z z) : GenLoop (TelescopeCoord (n + 1) m) Z z :=
  ⟨δ.1.comp ⟨telescopeInsert s, continuous_pi fun i => by
      by_cases h : i.1 = n
      · simp only [telescopeInsert, dif_pos h]; exact continuous_const
      · simp only [telescopeInsert, dif_neg h]; exact continuous_apply _⟩,
    fun t ⟨i, hi⟩ => δ.2 _ ⟨⟨i.1, Nat.le_of_succ_le i.2.1, i.2.2⟩, by
      have e : telescopeInsert s t ⟨i.1, Nat.le_of_succ_le i.2.1, i.2.2⟩ = t i :=
        dif_neg (Nat.succ_le_iff.1 i.2.1).ne'
      exact (congrArg (fun r : I => r = 0 ∨ r = 1) e).mpr hi⟩⟩

/-- The bonding map `Ω^{[n, m)} E_m → Ω^{[n, m+1)} E_{m+1}` of the telescope,
`γ ↦ (t ↦ σ(t_m, γ(t|_{[n, m)})))`: `Ω^{m-n}` of the adjoint structure map `E_m → ΩE_{m+1}`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeSuspend {n m : ℕ} (h : n ≤ m)
    (γ : GenLoop (TelescopeCoord n m) (E.space m) (E.base m)) :
    GenLoop (TelescopeCoord n (m + 1)) (E.space (m + 1)) (E.base (m + 1)) :=
  ⟨(E.structMap m).comp ⟨fun t => (t ⟨m, h, m.lt_succ_self⟩,
      γ fun i => t ⟨i.1, i.2.1, i.2.2.trans m.lt_succ_self⟩), (continuous_apply _).prodMk
      (γ.1.continuous.comp (continuous_pi fun _ => continuous_apply _))⟩, fun t ⟨i, hi⟩ => by
    change E.structMap m (t ⟨m, h, m.lt_succ_self⟩,
      γ fun i => t ⟨i.1, i.2.1, i.2.2.trans m.lt_succ_self⟩) = E.base (m + 1)
    by_cases hm : i.1 = m
    · obtain rfl : i = ⟨m, h, m.lt_succ_self⟩ := Subtype.ext hm
      rcases hi with hi | hi <;> rw [hi]
      exacts [E.structMap_zero m _, E.structMap_one m _]
    · exact (congrArg (fun x => E.structMap m (t ⟨m, h, m.lt_succ_self⟩, x))
        (γ.2 (fun i => t ⟨i.1, i.2.1, i.2.2.trans m.lt_succ_self⟩)
          ⟨⟨i.1, i.2.1, lt_of_le_of_ne (Nat.lt_succ_iff.1 i.2.2) hm⟩, hi⟩)).trans
        (E.structMap_base m _)⟩

/-- The stages `⨆_{m ≥ n} Ω^{[n, m)} E_m` of the telescope at level `n`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
abbrev TelescopeStage (n : ℕ) : Type u :=
  Σ m : {m : ℕ // n ≤ m}, GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1)

/-- The next stage, `(m, γ) ↦ (m + 1, σγ)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeNext {n : ℕ} (a : E.TelescopeStage n) : E.TelescopeStage n :=
  ⟨⟨a.1.1 + 1, a.1.2.trans a.1.1.le_succ⟩, E.telescopeSuspend a.1.2 a.2⟩

/-- The constant loop of the first stage, the basepoint of `(LE)_n`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeBase (n : ℕ) : E.TelescopeStage n :=
  ⟨⟨n, le_rfl⟩, GenLoop.const⟩

/-- The gluing of the reduced mapping telescope on the cylinders `Ω^{[n, m)} E_m × I`:
`((m, γ), 1) ~ ((m + 1, σγ), 0)`, and `((m, const), t) ~` the basepoint.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def mappingTelescopeRel (n : ℕ) (a b : E.TelescopeStage n × I) : Prop :=
  (a.2 = 1 ∧ b = (E.telescopeNext a.1, 0)) ∨
    (a.1.2 = GenLoop.const ∧ b = (E.telescopeBase n, 0))

/-- The level `(LE)_n → (LE)_{n+1}` map on stages: `(s, (m, γ)) ↦ (m + 1, (σγ)(s, -))`, the
coordinate `n` evaluated at `s`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeShift {n : ℕ} (s : I) (a : E.TelescopeStage n) : E.TelescopeStage (n + 1) :=
  ⟨⟨a.1.1 + 1, Nat.succ_le_succ a.1.2⟩, telescopeEval s (E.telescopeSuspend a.1.2 a.2)⟩

theorem telescopeShift_next {n : ℕ} (s : I) (a : E.TelescopeStage n) :
    E.telescopeShift s (E.telescopeNext a) = E.telescopeNext (E.telescopeShift s a) :=
  congrArg (Sigma.mk _) (GenLoop.ext _ _ fun _ =>
    congrArg (fun r => E.structMap (a.1.1 + 1) (r, _))
      (dif_neg (Nat.lt_succ_of_le a.1.2).ne'))

theorem telescopeSuspend_const {n m : ℕ} (h : n ≤ m) :
    E.telescopeSuspend h GenLoop.const = GenLoop.const :=
  GenLoop.ext _ _ fun _ => E.structMap_base m _

theorem telescopeEval_const {n m : ℕ} {Z : Type u} [TopologicalSpace Z] {z : Z} (s : I) :
    telescopeEval (n := n) (m := m) s (GenLoop.const : GenLoop _ Z z) = GenLoop.const :=
  GenLoop.ext _ _ fun _ => rfl

theorem telescopeShift_const {n : ℕ} (s : I) (m : {m : ℕ // n ≤ m}) :
    (E.telescopeShift s ⟨m, GenLoop.const⟩).2 = GenLoop.const :=
  (congrArg (telescopeEval s) (E.telescopeSuspend_const m.2)).trans (telescopeEval_const s)

theorem telescopeShift_end {n : ℕ} (s : I) (hs : s = 0 ∨ s = 1) (a : E.TelescopeStage n) :
    (E.telescopeShift s a).2 = GenLoop.const :=
  GenLoop.ext _ _ fun t => by
    change E.structMap a.1.1 (telescopeInsert s t ⟨a.1.1, a.1.2, a.1.1.lt_succ_self⟩,
      a.2 fun i => telescopeInsert s t ⟨i.1, i.2.1, i.2.2.trans a.1.1.lt_succ_self⟩) = _
    by_cases h : a.1.1 = n
    · rw [show telescopeInsert s t ⟨a.1.1, a.1.2, a.1.1.lt_succ_self⟩ = s from dif_pos h]
      rcases hs with rfl | rfl
      exacts [E.structMap_zero _ _, E.structMap_one _ _]
    · exact (congrArg (fun x => E.structMap a.1.1 (telescopeInsert s t ⟨a.1.1, a.1.2,
        a.1.1.lt_succ_self⟩, x)) (a.2.2 (fun i => telescopeInsert s t ⟨i.1, i.2.1,
          i.2.2.trans a.1.1.lt_succ_self⟩) ⟨⟨n, le_rfl, lt_of_le_of_ne a.1.2 (Ne.symm h)⟩,
            by rcases hs with rfl | rfl
               exacts [Or.inl (dif_pos rfl), Or.inr (dif_pos rfl)]⟩)).trans
        (E.structMap_base _ _)

theorem continuous_telescopeShift (n : ℕ) :
    Continuous fun p : I × E.TelescopeStage n => E.telescopeShift p.1 p.2 := by
  have hG : Continuous fun r : (Σ m : {m : ℕ // n ≤ m},
      GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1) × I) =>
      E.telescopeShift r.2.2 ⟨r.1, r.2.1⟩ :=
    continuous_sigma fun m => Continuous.comp (g := Sigma.mk (β := fun m' :
      {m' : ℕ // n + 1 ≤ m'} => GenLoop (TelescopeCoord (n + 1) m'.1) (E.space m'.1)
        (E.base m'.1)) ⟨m.1 + 1, Nat.succ_le_succ m.2⟩) continuous_sigmaMk
      (show Continuous fun x : GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1) × I =>
        telescopeEval x.2 (E.telescopeSuspend m.2 x.1) by
      have hins : Continuous fun q : I × (TelescopeCoord (n + 1) (m.1 + 1) → I) =>
          telescopeInsert q.1 q.2 := continuous_pi fun i => by
        by_cases h : i.1 = n
        · simp only [telescopeInsert, dif_pos h]; exact continuous_fst
        · simp only [telescopeInsert, dif_neg h]; exact (continuous_apply _).comp continuous_snd
      have hx : Continuous fun x : (GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1) ×
          I) × (TelescopeCoord (n + 1) (m.1 + 1) → I) => telescopeInsert x.1.2 x.2 :=
        hins.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
      exact (E.structMap _).continuous.comp (((continuous_apply _).comp hx).prodMk
        (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_pi fun _ => (continuous_apply _).comp hx)))))
  exact (hG.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap

/-- The `Ω`-spectrification `LE`: `(LE)_n` is the reduced mapping telescope
`Tel_m Ω^{[n, m)} E_m` (the print's `ho lim→ Ω^k E_{n+k}`), with structure map
`(s, [(m, γ), t]) ↦ [(m + 1, (σγ)(s, -)), t]`, the coordinate `n` evaluated at `s`.
Not claimed here: that `LE` is an `Ω`-spectrum, or that `E → LE` is a weak equivalence.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def omegaSpectrification : Prespectrum.{u} where
  space n := Quot (E.mappingTelescopeRel n)
  base n := Quot.mk _ (E.telescopeBase n, 0)
  structMap n := ⟨fun p => Quot.lift (fun a => Quot.mk (E.mappingTelescopeRel (n + 1))
      (E.telescopeShift p.1 a.1, a.2)) (by
        rintro ⟨a, t⟩ b (⟨ht, rfl⟩ | ⟨ha, rfl⟩)
        · refine Quot.sound (Or.inl ⟨ht, ?_⟩)
          exact congrArg (·, (0 : I)) (E.telescopeShift_next p.1 a)
        · obtain ⟨m, γ⟩ := a
          change γ = GenLoop.const at ha
          subst ha
          exact (Quot.sound (r := E.mappingTelescopeRel (n + 1))
            (Or.inr ⟨E.telescopeShift_const p.1 m, rfl⟩)).trans (Quot.sound
              (r := E.mappingTelescopeRel (n + 1))
                (Or.inr ⟨E.telescopeShift_const p.1 _, rfl⟩)).symm)
      p.2,
    isQuotientMap_quot_mk.continuous_lift_prod_right <| continuous_quot_mk.comp <|
      ((E.continuous_telescopeShift n).comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩
  structMap_zero n := Quot.ind fun a =>
    Quot.sound (Or.inr ⟨E.telescopeShift_end 0 (Or.inl rfl) a.1, rfl⟩)
  structMap_one n := Quot.ind fun a =>
    Quot.sound (Or.inr ⟨E.telescopeShift_end 1 (Or.inr rfl) a.1, rfl⟩)
  structMap_base n s := Quot.sound (Or.inr ⟨E.telescopeShift_const s _, rfl⟩)

/-- The unit `E → LE`, `y ↦ [(n, y), 0]` (the stage `m = n`, no loop coordinates, at the start
of its cylinder). Not claimed here: that it is a weak equivalence of spectra.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def toOmegaSpectrification : E ⟶ E.omegaSpectrification :=
  ⟨fun n => ⟨fun y => Quot.mk _ ((⟨⟨n, le_rfl⟩, ⟨ContinuousMap.const _ y, fun _ ⟨i, _⟩ =>
      (lt_irrefl _ (i.2.1.trans_lt i.2.2)).elim⟩⟩ : E.TelescopeStage n), (0 : I)),
    continuous_quot_mk.comp ((Continuous.comp (g := Sigma.mk (β := fun m :
      {m : ℕ // n ≤ m} => GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1))
        ⟨n, le_rfl⟩) continuous_sigmaMk (ContinuousMap.continuous_const'.subtype_mk _)).prodMk
          continuous_const)⟩,
    fun _ => rfl, fun n s y => congrArg (fun γ => Quot.mk (E.mappingTelescopeRel (n + 1))
      ((⟨⟨n + 1, le_rfl⟩, γ⟩ : E.TelescopeStage (n + 1)), (0 : I))) (GenLoop.ext _ _ fun t =>
        congrArg (fun r => E.structMap n (r, y))
          (show telescopeInsert s t ⟨n, le_rfl, n.lt_succ_self⟩ = s from dif_pos rfl).symm)⟩

variable {E}

/-- A map of prespectra on stages, `(m, γ) ↦ (m, f_m ∘ γ)`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def telescopeStageMap (f : E ⟶ F) {n : ℕ} (a : E.TelescopeStage n) : F.TelescopeStage n :=
  ⟨a.1, ⟨(f.app a.1.1).comp a.2.1, fun t ht =>
    (congrArg (f.app a.1.1) (a.2.2 t ht)).trans (f.app_base _)⟩⟩

theorem continuous_telescopeStageMap (f : E ⟶ F) (n : ℕ) :
    Continuous (telescopeStageMap f (n := n)) := by
  refine continuous_sigma fun m => ?_
  change Continuous fun γ : GenLoop (TelescopeCoord n m.1) (E.space m.1) (E.base m.1) =>
    Sigma.mk (β := fun m : {m : ℕ // n ≤ m} =>
    GenLoop (TelescopeCoord n m.1) (F.space m.1) (F.base m.1)) m
      ⟨(f.app m.1).comp γ.1, _⟩
  exact continuous_sigmaMk.comp (Continuous.subtype_mk
    ((ContinuousMap.continuous_postcomp (f.app m.1)).comp continuous_subtype_val) _)

/-- `L` on maps, `[(m, γ), t] ↦ [(m, f_m ∘ γ), t]`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def omegaSpectrificationMap (f : E ⟶ F) : E.omegaSpectrification ⟶ F.omegaSpectrification :=
  ⟨fun n => ⟨Quot.lift (fun a => Quot.mk (F.mappingTelescopeRel n) (telescopeStageMap f a.1, a.2))
      (by
        rintro ⟨a, t⟩ b (⟨ht, rfl⟩ | ⟨ha, rfl⟩)
        · refine Quot.sound (Or.inl ⟨ht, ?_⟩)
          exact congrArg (·, (0 : I)) (congrArg (Sigma.mk _)
            (GenLoop.ext _ _ fun _ => f.app_structMap _ _ _))
        · refine Quot.sound (Or.inr ⟨?_, congrArg (·, (0 : I)) (congrArg (Sigma.mk _)
            (GenLoop.ext _ _ fun _ => f.app_base n))⟩)
          exact GenLoop.ext _ _ fun y =>
            (congrArg (f.app a.1.1) (congrArg (fun γ => γ.1 y) ha)).trans (f.app_base _)),
    continuous_quot_lift _ (continuous_quot_mk.comp (Continuous.prodMk
      ((continuous_telescopeStageMap f n).comp continuous_fst) continuous_snd))⟩,
    fun n => congrArg (fun γ => Quot.mk (F.mappingTelescopeRel n)
      ((⟨⟨n, le_rfl⟩, γ⟩ : F.TelescopeStage n), (0 : I))) (GenLoop.ext _ _ fun _ => f.app_base n),
    fun n _ => Quot.ind fun a => congrArg (fun γ => Quot.mk (F.mappingTelescopeRel (n + 1))
      ((⟨⟨a.1.1.1 + 1, Nat.succ_le_succ a.1.1.2⟩, γ⟩ : F.TelescopeStage (n + 1)), a.2))
        (GenLoop.ext _ _ fun _ => f.app_structMap _ _ _)⟩

/-- The `Ω`-spectrification functor `L : Prespectrum ⥤ Prespectrum`; a `G`-spectrum `Y` gives
the `G`-spectrum `LY` by `Functor.mapAction`.
See more: freed-hopkins-reflection-positivity-invertible-phases, p. 41, unnumbered, prose.
Catalogue: ht-con-spectrum-associated-to-a-spectrum. -/
def omegaSpectrificationFunctor : Prespectrum.{u} ⥤ Prespectrum.{u} where
  obj E := E.omegaSpectrification
  map f := omegaSpectrificationMap f
  map_id _ := Hom.ext <| funext fun _ => ContinuousMap.ext <| Quot.ind fun ⟨⟨_, _⟩, _⟩ => rfl
  map_comp _ _ := Hom.ext <| funext fun _ => ContinuousMap.ext <| Quot.ind fun ⟨⟨_, _⟩, _⟩ => by
    rfl

end Prespectrum
