import Canon.AlgebraicTopology.Spectrum.SModule.RModule
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homeomorph.Lemmas

universe u v

open CategoryTheory OnePoint Topology unitInterval Function

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A prespectrum `X` is *cofibrant* if every adjoint structure map `σ̃ : X_V → Ω^{W-V} X_W` is a
based cofibration: for a pointed `(T, t₀)`, a based `f : Ω^{W-V} X_W → T` and a based homotopy
`H` of `X_V` starting at `f ∘ σ̃`, there is a based homotopy of `Ω^{W-V} X_W` from `f` extending
`H`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-cofibrant-prespectrum. -/
def Prespectrum.IsCofibrant (X : Prespectrum.{u, v} A) : Prop :=
  ∀ (V W : A) (h : V.1 ≤ W.1) (T : Type (max u v)) [TopologicalSpace T] (t₀ : T)
    (f : C(ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W), T))
    (H : C(X.space V × I, T)), f ⟨.const _ (X.base W), rfl⟩ = t₀ →
    (∀ t, H (X.base V, t) = t₀) → (∀ x, H (x, 0) = f (X.adjointStructureMap V W h x)) →
    ∃ H' : C(ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) × I, T),
      (∀ ω, H' (ω, 0) = f ω) ∧ (∀ t, H' (⟨.const _ (X.base W), rfl⟩, t) = t₀) ∧
        ∀ x t, H' (X.adjointStructureMap V W h x, t) = H (x, t)

variable (A) in
/-- `|N(V₀ ↓ A)|`: weights `t ≥ 0` of finite support and total `1` on a chain of levels `≥ V₀`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def IndexingSet.UpperNerve (V₀ : A) : Type u :=
  {t : A → ℝ // (∀ W, 0 ≤ t W) ∧ (support t).Finite ∧ ∑ᶠ W, t W = 1 ∧
    (support t).Pairwise (fun W W' => W.1 ≤ W'.1 ∨ W'.1 ≤ W.1) ∧ ∀ W ∈ support t, V₀.1 ≤ W.1}

/-- The CW topology on `|N(V₀ ↓ A)|`: the colimit of its finite subcomplexes, each a subspace of
`ℝ^s` for a finite set `s` of levels.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
instance (V₀ : A) : TopologicalSpace (A.UpperNerve V₀) :=
  ⨆ s : Finset A, .coinduced (Subtype.val : {t : A.UpperNerve V₀ // support t.1 ⊆ s} → _)
    (.induced (fun t (W : s) => t.1.1 W) inferInstance)

/-- `|N[V₀, V]| ⊆ |N(V₀ ↓ A)|`: the weights supported on levels `≤ V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
abbrev IndexingSet.IntervalNerve (V₀ V : A) : Type u :=
  {t : A.UpperNerve V₀ // ∀ W ∈ support t.1, W.1 ≤ V.1}

/-- The vertex `V` of `|N[V, V]|`, the weight `1` at `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def IndexingSet.IntervalNerve.vertex (V : A) : A.IntervalNerve V V := by
  classical
  have hs : support (fun W : A => if W = V then (1 : ℝ) else 0) ⊆ {V} := fun W hW =>
    Set.mem_singleton_iff.2 (by_contra fun h => hW (if_neg h))
  exact ⟨⟨_, fun W => by split_ifs <;> norm_num, (Set.finite_singleton V).subset hs,
    (finsum_eq_single _ V fun W h => if_neg h).trans (if_pos rfl),
    (Set.pairwise_singleton V _).mono hs, fun W hW => by rw [Set.mem_singleton_iff.1 (hs hW)]⟩,
    fun W hW => by rw [Set.mem_singleton_iff.1 (hs hW)]⟩

/-- `|N[V₁, V]| ⊆ |N[V₀, V]|` for `V₀ ≤ V₁`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def IndexingSet.IntervalNerve.ofLE {V₀ V₁ V : A} (h : V₀.1 ≤ V₁.1) (t : A.IntervalNerve V₁ V) :
    A.IntervalNerve V₀ V :=
  ⟨⟨t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2.1, t.1.2.2.2.2.1,
    fun W hW => h.trans (t.1.2.2.2.2.2 W hW)⟩, t.2⟩

/-- The sum `S^{V-V₀} ∧ S^{W-V} → S^{W-V₀}`, `(a, b) ↦ a + b`, for `V₀ ≤ V ≤ W`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def sphereAdd {V₀ V W : Submodule ℝ U} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h₀ : V₀ ≤ V) (h : V ≤ W) :
    C(OnePoint ↥(V ⊓ V₀ᗮ) × OnePoint ↥(W ⊓ Vᗮ), OnePoint ↥(W ⊓ V₀ᗮ)) where
  toFun p := Option.elim p.1 ∞ fun a => Option.elim p.2 ∞ fun b =>
    ((⟨a.1 + b.1, add_mem (h a.2.1) b.2.1, add_mem a.2.2 (Submodule.orthogonal_le h₀ b.2.2)⟩ :
      ↥(W ⊓ V₀ᗮ)) : OnePoint ↥(W ⊓ V₀ᗮ))
  continuous_toFun := by
    have key (a : ↥(V ⊓ V₀ᗮ)) (b : ↥(W ⊓ Vᗮ)) : ‖a.1‖ ≤ ‖a.1 + b.1‖ ∧ ‖b.1‖ ≤ ‖a.1 + b.1‖ := by
      have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a.1 b.1
        (Submodule.inner_right_of_mem_orthogonal a.2.1 b.2.2)
      constructor <;> nlinarith [norm_nonneg a.1, norm_nonneg b.1, norm_nonneg (a.1 + b.1)]
    refine continuous_iff_continuousAt.2 fun ⟨x, y⟩ => ?_
    induction x using OnePoint.rec with
    | coe a =>
      induction y using OnePoint.rec with
      | coe b =>
        have hc : Continuous fun p : ↥(V ⊓ V₀ᗮ) × ↥(W ⊓ Vᗮ) => ((⟨p.1.1 + p.2.1,
            add_mem (h p.1.2.1) p.2.2.1, add_mem p.1.2.2 (Submodule.orthogonal_le h₀ p.2.2.2)⟩ :
              ↥(W ⊓ V₀ᗮ)) : OnePoint ↥(W ⊓ V₀ᗮ)) :=
          continuous_coe.comp (((continuous_subtype_val.comp continuous_fst).add
            (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
        exact ((isOpenEmbedding_coe.prodMap isOpenEmbedding_coe).continuousAt_iff
          (Z := OnePoint ↥(W ⊓ V₀ᗮ)) (x := (a, b))).1 hc.continuousAt
      | infty =>
        refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K ⟨_, hK⟩ => ?_
        obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        filter_upwards [prod_mem_nhds Filter.univ_mem (hasBasis_nhds_infty.mem_of_mem
          ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ↥(W ⊓ Vᗮ)) R⟩)] with pq hpq
        obtain ⟨p, q⟩ := pq
        obtain ⟨-, hq⟩ := hpq
        induction p using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe p =>
          rcases hq with ⟨q, hq, rfl⟩ | rfl
          · refine Or.inl ⟨_, fun hK' => hq ?_, rfl⟩
            have h1 : ‖p.1 + q.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR hK')
            exact mem_closedBall_zero_iff.2 ((key p q).2.trans h1)
          · exact Or.inr rfl
    | infty =>
      refine hasBasis_nhds_infty.tendsto_right_iff.2 fun K ⟨_, hK⟩ => ?_
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      filter_upwards [prod_mem_nhds (hasBasis_nhds_infty.mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ↥(V ⊓ V₀ᗮ)) R⟩) Filter.univ_mem]
        with pq hpq
      obtain ⟨p, q⟩ := pq
      obtain ⟨hp, -⟩ := hpq
      rcases hp with ⟨p, hp, rfl⟩ | rfl
      · induction q using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe q =>
          refine Or.inl ⟨_, fun hK' => hp ?_, rfl⟩
          have h1 : ‖p.1 + q.1‖ ≤ R := mem_closedBall_zero_iff.1 (hR hK')
          exact mem_closedBall_zero_iff.2 ((key p q).1.trans h1)
      · exact Or.inr rfl

namespace Prespectrum

variable (D : Prespectrum.{u, max u v} A)

/-- The points `(V₀ ≤ V, t ∈ |N[V₀, V]|, x ∈ D_{V₀}, a ∈ S^{V-V₀})` before the hocolim
identifications.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
abbrev CylinderPre (V : A) : Type (max u v) :=
  Σ V₀ : {V₀ : A // V₀.1 ≤ V.1}, A.IntervalNerve V₀.1 V × D.space V₀.1 × OnePoint ↥(V.1 ⊓ V₀.1.1ᗮ)

/-- The identifications of `hocolim_{V₀ ≤ V} Σ^{V-V₀} D_{V₀}`: the wedge points `x = *` or `a = ∞`
are one point, and for `V₀ ≤ V₁` and `t ∈ |N[V₁, V]|`, `(V₀, t, x, a + b) ∼ (V₁, t, σ(x, a), b)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
inductive CylinderRel (V : A) : D.CylinderPre V → D.CylinderPre V → Prop
  | base (p q : D.CylinderPre V) : (p.2.2.1 = D.base p.1.1 ∨ p.2.2.2 = ∞) →
      (q.2.2.1 = D.base q.1.1 ∨ q.2.2.2 = ∞) → CylinderRel V p q
  | face (V₀ V₁ : A) (h₀₁ : V₀.1 ≤ V₁.1) (h₁ : V₁.1 ≤ V.1) (t : A.IntervalNerve V₁ V)
      (x : D.space V₀) (a : ↥(V₁.1 ⊓ V₀.1ᗮ)) (b : ↥(V.1 ⊓ V₁.1ᗮ)) (c : ↥(V.1 ⊓ V₀.1ᗮ))
      (hc : c.1 = a.1 + b.1) :
      CylinderRel V ⟨⟨V₀, h₀₁.trans h₁⟩, t.ofLE h₀₁, x, c⟩
        ⟨⟨V₁, h₁⟩, t, D.structureMap V₀ V₁ h₀₁ (x, a), b⟩

/-- The *cylinder construction* `KD`, `(KD)(V) = hocolim_{V₀ ≤ V} Σ^{V-V₀} D_{V₀}`, with structure
maps `[V₀, t, x, a] ∧ b ↦ [V₀, t, x, a + b]` (`Σ^{W-V}` commuting with the hocolim).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def cylinder : Prespectrum.{u, max u v} A where
  space V := Quot (D.CylinderRel V)
  base V := Quot.mk _ ⟨⟨V, le_rfl⟩, IndexingSet.IntervalNerve.vertex V, D.base V, ∞⟩
  structureMap V W h :=
    haveI := A.finiteDimensional_of_mem V.1 V.2
    haveI := A.finiteDimensional_of_mem W.1 W.2
    have hr : ∀ p q : D.CylinderPre V, D.CylinderRel V p q → (fun b => Quot.mk (D.CylinderRel W)
        ⟨⟨p.1.1, p.1.2.trans h⟩, ⟨p.2.1.1, fun X hX => (p.2.1.2 X hX).trans h⟩, p.2.2.1,
          sphereAdd p.1.2 h (p.2.2.2, b)⟩) = fun b => Quot.mk (D.CylinderRel W)
        ⟨⟨q.1.1, q.1.2.trans h⟩, ⟨q.2.1.1, fun X hX => (q.2.1.2 X hX).trans h⟩, q.2.2.1,
          sphereAdd q.1.2 h (q.2.2.2, b)⟩ := by
      rintro _ _ (⟨⟨V₀, t, x, a⟩, ⟨V₀', t', x', a'⟩, hp, hq⟩ | ⟨V₀, V₁, h₀₁, h₁, t, x, a, b, c, hc⟩)
      · funext b
        refine Quot.sound (.base _ _ ?_ ?_)
        · rcases hp with hp | hp
          · exact Or.inl hp
          · obtain rfl : a = ∞ := hp
            exact Or.inr rfl
        · rcases hq with hq | hq
          · exact Or.inl hq
          · obtain rfl : a' = ∞ := hq
            exact Or.inr rfl
      · funext d
        induction d using OnePoint.rec with
        | infty => exact Quot.sound (.base _ _ (Or.inr rfl) (Or.inr rfl))
        | coe d =>
          exact Quot.sound (.face V₀ V₁ h₀₁ (h₁.trans h) ⟨t.1, fun X hX => (t.2 X hX).trans h⟩ x a
            ⟨b.1 + d.1, add_mem (h b.2.1) d.2.1, add_mem b.2.2 (Submodule.orthogonal_le h₁ d.2.2)⟩ _
            (by simp only [hc, add_assoc]))
    { toFun := fun p => Quot.lift _ hr p.1 p.2
      continuous_toFun := by
        refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
        have hc : Continuous fun s : Σ i : {V₀ : A // V₀.1 ≤ V.1}, (A.IntervalNerve i.1 V ×
            D.space i.1 × OnePoint ↥(V.1 ⊓ i.1.1ᗮ)) × OnePoint ↥(W.1 ⊓ V.1ᗮ) =>
            Quot.mk (D.CylinderRel W) (⟨⟨s.1.1, s.1.2.trans h⟩, ⟨s.2.1.1.1,
              fun X hX => (s.2.1.1.2 X hX).trans h⟩, s.2.1.2.1,
                sphereAdd s.1.2 h (s.2.1.2.2, s.2.2)⟩ : D.CylinderPre W) :=
          continuous_sigma fun i => by
            show Continuous fun a : (A.IntervalNerve i.1 V × D.space i.1 ×
                OnePoint ↥(V.1 ⊓ i.1.1ᗮ)) × OnePoint ↥(W.1 ⊓ V.1ᗮ) =>
              Quot.mk (D.CylinderRel W) (⟨⟨i.1, i.2.trans h⟩, ⟨a.1.1.1,
                fun X hX => (a.1.1.2 X hX).trans h⟩, a.1.2.1,
                  sphereAdd i.2 h (a.1.2.2, a.2)⟩ : D.CylinderPre W)
            exact continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).subtype_mk
              _).prodMk <| (continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk <|
                (sphereAdd i.2 h).continuous.comp
                  ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
        exact hc.comp Homeomorph.sigmaProdDistrib.continuous }
  structureMap_base V W h b := Quot.sound (.base _ _ (Or.inr rfl) (Or.inr rfl))
  structureMap_infty V W h y := by
    induction y using Quot.ind with | mk q => ?_
    obtain ⟨V₀, t, x, a⟩ := q
    induction a using OnePoint.rec <;> exact Quot.sound (.base _ _ (Or.inr rfl) (Or.inr rfl))
  structureMap_self V y := by
    induction y using Quot.ind with | mk q => ?_
    obtain ⟨⟨V₀, h₀⟩, t, x, a⟩ := q
    induction a using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg (fun z => Quot.mk (D.CylinderRel V) ⟨⟨V₀, h₀⟩, t, x, OnePoint.some z⟩)
        (Subtype.ext (add_zero a.1))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ y a b := by
    induction y using Quot.ind with | mk q => ?_
    obtain ⟨⟨V₀, h₀⟩, t, x, c⟩ := q
    induction c using OnePoint.rec with
    | infty => rfl
    | coe c =>
      exact congrArg (fun z => Quot.mk (D.CylinderRel V₃) ⟨⟨V₀, h₀.trans (h₁₂.trans h₂₃)⟩,
        ⟨t.1, fun X hX => (t.2 X hX).trans (h₁₂.trans h₂₃)⟩, x, OnePoint.some z⟩)
        (Subtype.ext (add_assoc c.1 a.1 b.1))

/-- The map of prespectra `r : KD → D`, `[V₀, t, x, a] ↦ σ(x, a)`, induced by the structure maps
`σ : Σ^{V-V₀} D_{V₀} → D_V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def cylinderRetraction : D.cylinder ⟶ D :=
  have hr : ∀ (V : A) (p q : D.CylinderPre V), D.CylinderRel V p q →
      D.structureMap p.1.1 V p.1.2 p.2.2 = D.structureMap q.1.1 V q.1.2 q.2.2 := by
    have key : ∀ (V V₀ : A) (h₀ : V₀.1 ≤ V.1) x a, (x = D.base V₀ ∨ a = ∞) →
        D.structureMap V₀ V h₀ (x, a) = D.base V := by
      rintro V V₀ h₀ x a (rfl | rfl)
      exacts [D.structureMap_base _ _ _ _, D.structureMap_infty _ _ _ _]
    rintro V _ _ (⟨p, q, hp, hq⟩ | ⟨V₀, V₁, h₀₁, h₁, t, x, a, b, c, hc⟩)
    · exact (key _ _ _ _ _ hp).trans (key _ _ _ _ _ hq).symm
    · refine Eq.trans ?_ (D.structureMap_trans V₀ V₁ V h₀₁ h₁ x a b).symm
      exact congrArg (fun z => D.structureMap V₀ V (h₀₁.trans h₁) (x, OnePoint.some z))
        (Subtype.ext hc)
  ⟨fun V => ⟨Quot.lift _ (hr V), continuous_quot_lift _ (continuous_sigma fun i =>
      (D.structureMap i.1 V i.2).continuous.comp continuous_snd)⟩,
    fun V => D.structureMap_infty V V le_rfl (D.base V), fun V W h ⟨y, b⟩ => by
      induction y using Quot.ind with | mk q => ?_
      obtain ⟨⟨V₀, h₀⟩, t, x, a⟩ := q
      induction a using OnePoint.rec with
      | infty =>
        exact (D.structureMap_infty V₀ W _ x).trans ((D.structureMap_base V W h b).symm.trans
          (congrArg (fun z => D.structureMap V W h (z, b)) (D.structureMap_infty V₀ V h₀ x).symm))
      | coe a =>
        induction b using OnePoint.rec with
        | infty =>
          exact (D.structureMap_infty V₀ W _ x).trans (D.structureMap_infty V W h _).symm
        | coe b => exact (D.structureMap_trans V₀ V W h₀ h x a b).symm⟩

/-- The map `j : D_V → (KD)(V)`, `x ↦ [V, V, x, 0]`, from the terminal level `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def cylinderInclusion (V : A) : C(D.space V, D.cylinder.space V) :=
  ⟨fun x => Quot.mk (D.CylinderRel V) ⟨⟨V, le_rfl⟩, IndexingSet.IntervalNerve.vertex V, x,
    OnePoint.some 0⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))⟩

/-- The action `Kf : KD → KE`, `[V₀, t, x, a] ↦ [V₀, t, f x, a]`, of `K` on a map `f : D → E`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def cylinderMap {D E : Prespectrum.{u, max u v} A} (f : D ⟶ E) : D.cylinder ⟶ E.cylinder :=
  have hr : ∀ (V : A) (p q : D.CylinderPre V), D.CylinderRel V p q →
      (Quot.mk (E.CylinderRel V) ⟨p.1, p.2.1, f.map p.1.1 p.2.2.1, p.2.2.2⟩ : E.cylinder.space V) =
        Quot.mk (E.CylinderRel V) ⟨q.1, q.2.1, f.map q.1.1 q.2.2.1, q.2.2.2⟩ := by
    intro V
    have key : ∀ (V₀ : A) x (a : OnePoint ↥(V.1 ⊓ V₀.1ᗮ)), (x = D.base V₀ ∨ a = ∞) →
        (f.map V₀ x = E.base V₀ ∨ a = ∞) := fun V₀ x a =>
      Or.imp_left fun h => (congrArg (f.map V₀) h).trans (f.map_base V₀)
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨V₀, V₁, h₀₁, h₁, t, x, a, b, c, hc⟩)
    · exact Quot.sound (.base _ _ (key _ _ _ hp) (key _ _ _ hq))
    · refine (Quot.sound (.face V₀ V₁ h₀₁ h₁ t (f.map V₀ x) a b c hc)).trans ?_
      exact congrArg (fun z => Quot.mk (E.CylinderRel V) ⟨⟨V₁, h₁⟩, t, z, OnePoint.some b⟩)
        (f.map_structureMap V₀ V₁ h₀₁ (x, OnePoint.some a)).symm
  ⟨fun V => ⟨Quot.lift _ (hr V), continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun i => continuous_sigmaMk.comp (continuous_fst.prodMk
        (((f.map i.1).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd)))))⟩,
    fun V => Quot.sound (.base _ _ (Or.inr rfl) (Or.inr rfl)),
    fun V W h ⟨y, b⟩ => by
      induction y using Quot.ind with | mk q => rfl⟩

end Prespectrum

/-- The cylinder `KE = LKιE` of a spectrum: a spectrum with a map `η : K(ιE) → KE` through which
every map from `K(ιE)` to a spectrum factors uniquely.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
structure Spectrum.CylinderSpectrum (E : Spectrum.{u, max u v} A) where
  /-- The spectrum `KE`. -/
  spectrum : Spectrum.{u, max u v} A
  /-- The unit `η : K(ιE) → KE`. -/
  unit : E.obj.cylinder ⟶ spectrum.obj
  /-- Every map from `K(ιE)` to a spectrum factors uniquely through `η`. -/
  universal : ∀ E' : Spectrum.{u, max u v} A,
    Function.Bijective fun g : spectrum ⟶ E' => unit ≫ g.hom

/-- The map `r = Lr : KE → E` of a spectrum: the factorisation of `r : K(ιE) → ιE` through `η`,
which exists and is unique by `Spectrum.CylinderSpectrum.universal`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. X.
See more: Weibel, The K-book, Chapter IV, §3, Characterization 3.1; Lurie, Kerodon, 10.1.1.
Catalogue: ht-con-the-cylinder-construction-k. -/
def Spectrum.CylinderSpectrum.retraction {E : Spectrum.{u, max u v} A} (K : E.CylinderSpectrum) :
    K.spectrum ⟶ E :=
  haveI : Nonempty (K.spectrum ⟶ E) := ⟨ObjectProperty.homMk (Prespectrum.constHom _ _)⟩
  Classical.epsilon fun g : K.spectrum ⟶ E => K.unit ≫ g.hom = E.obj.cylinderRetraction

/-- A presentation of `i : E → E'` as `Σ^∞_V A → Σ^∞_V B` (`ShiftDesuspension`), `B` a finite
based (Hausdorff) CW complex whose basepoint is a `0`-cell, `A` a subcomplex containing the
basepoint, `i` induced by `A ⊆ B`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VII.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 4.6; Elmendorf, Kriz,
Mandell, May, Modern foundations for stable homotopy theory, Examples 1.1.
Catalogue: ht-def-finite-pair-of-spectra-of-l-spectra-and-of-r-modules. -/
structure Spectrum.FinitePairData {E E' : Spectrum.{u, v} A} (i : E ⟶ E') where
  /-- The level `V`, of dimension `q`. -/
  level : A
  /-- The complex `B`. -/
  space : Type v
  [topologicalSpace : TopologicalSpace space]
  [t2Space : T2Space space]
  [cwComplex : Topology.CWComplex (Set.univ : Set space)]
  [finite : Topology.CWComplex.Finite (Set.univ : Set space)]
  /-- The subcomplex `A`. -/
  subcomplex : Topology.CWComplex.Subcomplex (Set.univ : Set space)
  /-- The basepoint of `B`. -/
  basepoint : space
  /-- The basepoint is a vertex (`0`-cell) of `B`. -/
  basepoint_mem_skeleton : basepoint ∈ Topology.CWComplex.skeleton (Set.univ : Set space) 0
  basepoint_mem : basepoint ∈ subcomplex
  /-- `Σ^∞_V A`. -/
  source : ShiftDesuspension.{u, v, v} level (⟨basepoint, basepoint_mem⟩ : subcomplex)
  /-- `Σ^∞_V B`. -/
  target : ShiftDesuspension.{u, v, v} level basepoint
  /-- `E ≅ Σ^∞_V A`. -/
  sourceIso : E ≅ source.spectrum
  /-- `E' ≅ Σ^∞_V B`. -/
  targetIso : E' ≅ target.spectrum
  /-- Under these isomorphisms `i` is `Σ^∞_V` of the inclusion `A ⊆ B`. -/
  comm : ∀ W h, ((sourceIso.inv ≫ i ≫ targetIso.hom).hom.map W).comp (source.unit.map W h) =
    (target.unit.map W h).comp ((ContinuousMap.id _).prodMap ⟨Subtype.val, continuous_subtype_val⟩)

attribute [instance] Spectrum.FinitePairData.topologicalSpace Spectrum.FinitePairData.t2Space
  Spectrum.FinitePairData.cwComplex Spectrum.FinitePairData.finite

/-- The *finite pairs of spectra*: the maps `Σ^∞_q A → Σ^∞_q B` of finite CW pairs `(B, A)`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VII.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 4.6; Elmendorf, Kriz,
Mandell, May, Modern foundations for stable homotopy theory, Examples 1.1.
Catalogue: ht-def-finite-pair-of-spectra-of-l-spectra-and-of-r-modules. -/
def Spectrum.finitePair : MorphismProperty (Spectrum.{u, v} A) := fun _ _ i =>
  Nonempty (Spectrum.FinitePairData i)

/-- The *finite pairs of `𝕃`-spectra*: (up to isomorphism) `𝕃` applied to finite pairs of spectra.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VII.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 4.6; Elmendorf, Kriz,
Mandell, May, Modern foundations for stable homotopy theory, Examples 1.1.
Catalogue: ht-def-finite-pair-of-spectra-of-l-spectra-and-of-r-modules. -/
def Spectrum.finitePairAlgebra (𝕃 : Monad (Spectrum.{u, v} A)) : MorphismProperty 𝕃.Algebra :=
  (Spectrum.finitePair (A := A)).map 𝕃.free

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The *finite pairs of `R`-modules*: (up to isomorphism) the free `R`-module functor
`F_R = R ∧_S (S ∧_𝕃 𝕃(−))` applied to finite pairs of spectra.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Ch. VII.
See more: Mandell, May, Equivariant orthogonal spectra and S-modules, Definition 4.6; Elmendorf, Kriz,
Mandell, May, Modern foundations for stable homotopy theory, Examples 1.1.
Catalogue: ht-def-finite-pair-of-spectra-of-l-spectra-and-of-r-modules. -/
def LSmashStructure.finitePairRModule {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)
    (R : L.SAlgebra) : MorphismProperty R.Mod :=
  fun _ _ f => ∃ (E E' : Spectrum.{u, v} 𝕌) (i : E ⟶ E'), Spectrum.finitePair i ∧
    Nonempty (Arrow.mk (L.smashRModuleMap R ((L.smash.obj L.sphere).map (𝕃.free.map i))) ≅
      Arrow.mk f)

end CoordinateFree

/-- An ordinal `α` is `γ`-*filtered* if every set of ordinals `< α` cofinal in `α` has cardinality
`> γ`: `γ < cof α`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.2.12.
Catalogue: ht-def-filtered-ordinal. -/
def Ordinal.IsFiltered (γ : Cardinal.{u}) (α : Ordinal.{u}) : Prop := γ < α.cof
