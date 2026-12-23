import Canon.AlgebraicTopology.Spectrum.LEC.Cylinder
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Homotopy.Basic

universe u v

open CategoryTheory OnePoint Topology unitInterval Cardinal Function

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- Every spectrum is a cofibrant prespectrum: a homeomorphism `σ̃` is a based cofibration. -/
theorem Prespectrum.isCofibrant_of_isSpectrum (X : Prespectrum.{u, v} A)
    (hX : Prespectrum.IsSpectrum X) : X.IsCofibrant := by
  intro V W h T _ t₀ f H hf hH hH0
  let e := IsHomeomorph.homeomorph _ (hX V W h)
  have he : ∀ ω, X.adjointStructureMap V W h (e.symm ω) = ω := e.apply_symm_apply
  have he' : ∀ x, e.symm (X.adjointStructureMap V W h x) = x := e.symm_apply_apply
  have hb : e.symm ⟨.const _ (X.base W), rfl⟩ = X.base V := by
    rw [e.symm_apply_eq]
    exact Subtype.ext (ContinuousMap.ext fun a => (X.structureMap_base V W h a).symm)
  refine ⟨⟨fun p => H (e.symm p.1, p.2), H.continuous.comp
    ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩, fun ω => ?_, fun t => ?_,
    fun x t => ?_⟩
  · show H (e.symm ω, 0) = f ω
    rw [hH0, he]
  · show H (e.symm ⟨.const _ (X.base W), rfl⟩, t) = t₀
    rw [hb, hH]
  · show H (e.symm (X.adjointStructureMap V W h x), t) = H (x, t)
    rw [he']

/-- The adjoint structure maps of a cofibrant prespectrum are injective (cofibrations are). -/
theorem Prespectrum.IsCofibrant.injective_adjointStructureMap {X : Prespectrum.{u, v} A}
    (hX : X.IsCofibrant) (V W : A) (h : V.1 ≤ W.1) :
    Function.Injective (X.adjointStructureMap V W h) := by
  classical
  let : TopologicalSpace (ULift.{u} (Option (X.space V))) := ⊤
  let H : C(X.space V × I, ULift.{u} (Option (X.space V))) :=
    ⟨fun p => if p.2 = 0 ∨ p.1 = X.base V then ⟨none⟩ else ⟨Option.some p.1⟩, continuous_top⟩
  obtain ⟨H', -, -, hH'⟩ := hX V W h (ULift.{u} (Option (X.space V))) ⟨none⟩
    (ContinuousMap.const _ ⟨none⟩) H rfl (fun t => if_pos (Or.inr rfl))
    (fun x => if_pos (Or.inl rfl))
  intro x y hxy
  have key : H (x, 1) = H (y, 1) :=
    (hH' x 1).symm.trans ((congrArg (fun ω => H' (ω, 1)) hxy).trans (hH' y 1))
  have h1 : (1 : I) ≠ 0 := fun h => by simpa using congrArg Subtype.val h
  by_cases hx : x = X.base V <;> by_cases hy : y = X.base V
  · exact hx.trans hy.symm
  · simp [H, h1, hx, hy] at key
  · simp [H, h1, hx, hy] at key
  · simpa [H, h1, hx, hy] using key

/-- `r ∘ j = id`: the retraction `r : KD → D` undoes `j : D_V → (KD)(V)`. -/
theorem Prespectrum.cylinderRetraction_cylinderInclusion (D : Prespectrum.{u, max u v} A) (V : A)
    (x : D.space V) : D.cylinderRetraction.map V (D.cylinderInclusion V x) = x :=
  D.structureMap_self V x

/-- The cylinder of the trivial prespectrum is trivial: each `(KD)(V)` is a point. -/
theorem Prespectrum.subsingleton_cylinder_space (D : Prespectrum.{u, max u v} A)
    (hD : ∀ V, Subsingleton (D.space V)) (V : A) : Subsingleton (D.cylinder.space V) := by
  refine ⟨fun y z => ?_⟩
  induction y using Quot.ind with | mk p => ?_
  induction z using Quot.ind with | mk q => ?_
  exact Quot.sound (.base p q (Or.inl ((hD _).allEq _ _)) (Or.inl ((hD _).allEq _ _)))

/-- At the terminal vertex `V` the summand `Σ^{V-V₀} D_{V₀}` of `(KD)(V)` is glued to `D_V` by `σ`:
`[V₀, V, x, a] = j(σ(x, a))`. -/
theorem Prespectrum.cylinder_mk_vertex (D : Prespectrum.{u, max u v} A) (V₀ V : A)
    (h : V₀.1 ≤ V.1) (x : D.space V₀) (a : ↥(V.1 ⊓ V₀.1ᗮ)) :
    (Quot.mk (D.CylinderRel V) ⟨⟨V₀, h⟩, (IndexingSet.IntervalNerve.vertex V).ofLE h, x,
      OnePoint.some a⟩ : D.cylinder.space V) =
      D.cylinderInclusion V (D.structureMap V₀ V h (x, OnePoint.some a)) :=
  Quot.sound (.face V₀ V h le_rfl _ x a 0 a (add_zero _).symm)

/-- For a spectrum `E`, `r : K(ιE) → ιE` factors through `KE = LKιE`. -/
theorem Spectrum.CylinderSpectrum.exists_retraction {E : Spectrum.{u, max u v} A}
    (K : E.CylinderSpectrum) : ∃ g : K.spectrum ⟶ E, K.unit ≫ g.hom = E.obj.cylinderRetraction :=
  (K.universal E).2 _

/-- `r = Lr : KE → E` restricts along `η : K(ιE) → KE` to `r : K(ιE) → ιE`. -/
theorem Spectrum.CylinderSpectrum.unit_retraction {E : Spectrum.{u, max u v} A}
    (K : E.CylinderSpectrum) : K.unit ≫ K.retraction.hom = E.obj.cylinderRetraction :=
  Classical.epsilon_spec ((K.universal E).2 _)

/-- `K` preserves identities: `K(𝟙 D) = 𝟙 (KD)`. -/
theorem Prespectrum.cylinderMap_id (D : Prespectrum.{u, max u v} A) :
    Prespectrum.cylinderMap (𝟙 D) = 𝟙 D.cylinder := by
  refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun y => ?_)
  induction y using Quot.ind with | mk q => rfl

/-- `r : KD → D` is natural: `f ∘ r_D = r_E ∘ Kf`. -/
theorem Prespectrum.cylinderRetraction_naturality {D E : Prespectrum.{u, max u v} A}
    (f : D ⟶ E) : D.cylinderRetraction ≫ f = Prespectrum.cylinderMap f ≫ E.cylinderRetraction := by
  refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun y => ?_)
  induction y using Quot.ind with | mk q => ?_
  exact f.map_structureMap q.1.1 V q.1.2 q.2.2

open scoped Classical in
/-- The straight-line path `t ↦ (1 - s) t + s δ_V` in `|N[V₀, V]|`. -/
private noncomputable def IndexingSet.IntervalNerve.toVertex {V₀ V : A} (h : V₀.1 ≤ V.1)
    (t : A.IntervalNerve V₀ V) (s : I) : A.IntervalNerve V₀ V := by
  let f : A → ℝ := fun W => (1 - (s : ℝ)) * t.1.1 W + s * if W = V then 1 else 0
  have hs : support f ⊆ insert V (support t.1.1) := fun W hW => by
    by_contra hc
    simp only [Set.mem_insert_iff, Function.mem_support, not_or, not_not] at hc
    exact hW (by simp [f, hc.1, hc.2])
  have ht : (support fun W => (1 - (s : ℝ)) * t.1.1 W).Finite :=
    t.1.2.2.1.subset fun W hW => Function.mem_support.2 fun h => hW (by simp [h])
  have hδ : (support fun W : A => (s : ℝ) * if W = V then 1 else 0).Finite :=
    (Set.finite_singleton V).subset fun W hW => by
      by_contra hc
      exact hW (by simp [if_neg (Set.mem_singleton_iff.not.1 hc)])
  refine ⟨⟨f, fun W => add_nonneg (mul_nonneg (sub_nonneg.2 s.2.2) (t.1.2.1 W))
    (mul_nonneg s.2.1 (by split_ifs <;> norm_num)), (t.1.2.2.1.insert V).subset hs, ?_,
    (Set.pairwise_insert.2 ⟨t.1.2.2.2.2.1, fun W hW _ => ⟨Or.inr (t.2 W hW),
      Or.inl (t.2 W hW)⟩⟩).mono hs, fun W hW => ?_⟩, fun W hW => ?_⟩
  · rw [finsum_add_distrib ht hδ, ← mul_finsum, ← mul_finsum, t.1.2.2.2.1,
      (finsum_eq_single _ V fun W h => if_neg h).trans (if_pos rfl)]
    ring
  · rcases hs hW with rfl | hW
    exacts [h, t.1.2.2.2.2.2 W hW]
  · rcases hs hW with rfl | hW
    exacts [le_rfl, t.2 W hW]

private lemma IndexingSet.IntervalNerve.support_toVertex {V₀ V : A} (h : V₀.1 ≤ V.1)
    (t : A.IntervalNerve V₀ V) (s : I) :
    support (IndexingSet.IntervalNerve.toVertex h t s).1.1 ⊆ insert V (support t.1.1) :=
  fun W hW => by
    by_contra hc
    simp only [Set.mem_insert_iff, Function.mem_support, not_or, not_not] at hc
    exact hW (by simp [IndexingSet.IntervalNerve.toVertex, hc.1, hc.2])

/-- The finite subcomplex of `|N[V₀, V]|` of weights supported in `s`, with the topology of
`ℝ^s`. -/
private def IndexingSet.IntervalNerve.Piece (V₀ V : A) (s : Finset A) : Type u :=
  {c : A.IntervalNerve V₀ V // support c.1.1 ⊆ s}

private instance (V₀ V : A) (s : Finset A) :
    TopologicalSpace (IndexingSet.IntervalNerve.Piece V₀ V s) :=
  .induced (fun c (W : s) => c.1.1.1 W) inferInstance

private lemma continuous_comp_of {X Y Z : Type*} {tX : TopologicalSpace X}
    {tY : TopologicalSpace Y} {tZ : TopologicalSpace Z} {g : Y → Z} {f : X → Y}
    (hg : Continuous[tY, tZ] g) (hf : Continuous[tX, tY] f) : Continuous[tX, tZ] (g ∘ f) :=
  @Continuous.comp X Y Z tX tY tZ f g hg hf

/-- A finite subcomplex `{t | support t ⊆ s}` of `|N(V₀ ↓ A)|`, topologised in `ℝ^s`, maps
continuously into `|N(V₀ ↓ A)|`. -/
private lemma IndexingSet.UpperNerve.continuous_val (V₀ : A) (s : Finset A) :
    Continuous[.induced (fun t (W : s) => t.1.1 W) inferInstance, inferInstance]
      (Subtype.val : {t : A.UpperNerve V₀ // support t.1 ⊆ s} → A.UpperNerve V₀) :=
  continuous_iSup_rng (i := s) continuous_coinduced_rng

/-- `|N[V₀, V]|`, closed in `|N(V₀ ↓ A)|`, carries the colimit topology of its finite pieces. -/
private lemma IndexingSet.IntervalNerve.isQuotientMap_piece (V₀ V : A) :
    IsQuotientMap fun p : Σ s : Finset A, IndexingSet.IntervalNerve.Piece V₀ V s => p.2.1 := by
  classical
  have hc : Continuous fun p : Σ s : Finset A, IndexingSet.IntervalNerve.Piece V₀ V s => p.2.1 :=
    continuous_sigma fun s => by
      have := continuous_comp_of (IndexingSet.UpperNerve.continuous_val V₀ s)
        (continuous_induced_rng.2 continuous_induced_dom :
          Continuous[inferInstance, .induced (fun t (W : s) => t.1.1 W) inferInstance]
            fun c : IndexingSet.IntervalNerve.Piece V₀ V s =>
              (⟨c.1.1, c.2⟩ : {t : A.UpperNerve V₀ // support t.1 ⊆ s}))
      exact continuous_induced_rng.2 this
  refine isQuotientMap_iff_isClosed.2 ⟨fun c =>
    ⟨⟨c.1.2.2.1.toFinset, c, by simp⟩, rfl⟩, fun S => ⟨fun hS => hS.preimage hc, fun hS => ?_⟩⟩
  refine isClosed_induced_iff.2 ⟨Subtype.val '' S, ?_, Subtype.val_injective.preimage_image S⟩
  refine isClosed_iSup_iff.2 fun s => isClosed_coinduced.2 ?_
  obtain ⟨F, hF, hFS⟩ := isClosed_induced_iff.1 (isClosed_sigma_iff.1 hS s)
  let Z : Set (s → ℝ) := ⋂ (W : s) (_ : ¬ W.1.1 ≤ V.1), {y | y W = 0}
  have hZ : IsClosed Z :=
    isClosed_iInter fun W => isClosed_iInter fun _ => isClosed_eq (continuous_apply W)
      continuous_const
  refine isClosed_induced_iff.2 ⟨F ∩ Z, hF.inter hZ, Set.ext fun t => ⟨fun ⟨hF', hZ'⟩ => ?_, ?_⟩⟩
  · have hle : ∀ W ∈ support t.1.1, W.1 ≤ V.1 := fun W hW => by
      by_contra hW'
      exact hW (Set.mem_iInter₂.1 hZ' ⟨W, t.2 hW⟩ hW')
    have : (⟨⟨t.1, hle⟩, t.2⟩ : IndexingSet.IntervalNerve.Piece V₀ V s) ∈ Sigma.mk s ⁻¹'
        ((fun p : Σ s : Finset A, IndexingSet.IntervalNerve.Piece V₀ V s => p.2.1) ⁻¹' S) := by
      rw [← hFS]
      exact hF'
    exact ⟨_, this, rfl⟩
  · rintro ⟨c, hcS, hct⟩
    have hcs : support c.1.1 ⊆ s := hct ▸ t.2
    have : (⟨c, hcs⟩ : IndexingSet.IntervalNerve.Piece V₀ V s) ∈ Sigma.mk s ⁻¹'
        ((fun p : Σ s : Finset A, IndexingSet.IntervalNerve.Piece V₀ V s => p.2.1) ⁻¹' S) := hcS
    rw [← hFS] at this
    refine ⟨?_, Set.mem_iInter₂.2 fun W hW => ?_⟩
    · show (fun W : s => t.1.1 W) ∈ F
      rw [← hct]
      exact this
    show t.1.1 W = 0
    rw [← hct]
    by_contra h
    exact hW (c.2 W h)

private lemma IndexingSet.IntervalNerve.continuous_toVertex {V₀ V : A} (h : V₀.1 ≤ V.1) :
    Continuous fun p : A.IntervalNerve V₀ V × I =>
      IndexingSet.IntervalNerve.toVertex h p.1 p.2 := by
  classical
  refine (IndexingSet.IntervalNerve.isQuotientMap_piece V₀ V).continuous_lift_prod_left ?_
  have hc : Continuous fun q : Σ s : Finset A, IndexingSet.IntervalNerve.Piece V₀ V s × I =>
      IndexingSet.IntervalNerve.toVertex h q.2.1.1 q.2.2 :=
    continuous_sigma fun s => by
      have hsupp : ∀ q : IndexingSet.IntervalNerve.Piece V₀ V s × I,
          support (IndexingSet.IntervalNerve.toVertex h q.1.1 q.2).1.1 ⊆ ↑(insert V s) :=
        fun q => (IndexingSet.IntervalNerve.support_toVertex h q.1.1 q.2).trans
          (by rw [Finset.coe_insert]; exact Set.insert_subset_insert q.1.2)
      have hW : ∀ W : A, Continuous fun q : IndexingSet.IntervalNerve.Piece V₀ V s × I =>
          q.1.1.1.1 W := fun W => by
        by_cases hWs : W ∈ s
        · exact (continuous_apply (⟨W, hWs⟩ : s)).comp ((continuous_induced_dom : Continuous
            fun c : IndexingSet.IntervalNerve.Piece V₀ V s => fun W : s => c.1.1.1 W).comp
              continuous_fst)
        · refine (continuous_const :
            Continuous fun _ : IndexingSet.IntervalNerve.Piece V₀ V s × I => (0 : ℝ)).congr
              fun q => ?_
          by_contra hq
          exact hWs (q.1.2 (Function.mem_support.2 (Ne.symm hq)))
      have hf : Continuous[inferInstance,
          .induced (fun t (W : ↥(insert V s)) => t.1.1 W) inferInstance]
          fun q : IndexingSet.IntervalNerve.Piece V₀ V s × I => (⟨_, hsupp q⟩ :
            {t : A.UpperNerve V₀ // support t.1 ⊆ ↑(insert V s)}) :=
        continuous_induced_rng.2 <| continuous_pi fun W =>
          ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul (hW W.1)).add
            ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
      have := continuous_comp_of (IndexingSet.UpperNerve.continuous_val V₀ _) hf
      exact continuous_induced_rng.2 this
  exact hc.comp Homeomorph.sigmaProdDistrib.continuous

/-- Test (general form of EKMM Example 5.2): `j_V ∘ r_V ≃ id` on `(KD)(V)`, by the straight-line
homotopy `[V₀, t, x, a] ↦ [V₀, (1 - s) t + s δ_V, x, a]`; with `r ∘ j = id`, `r_V` is a homotopy
equivalence with inverse `j_V`. (For `D = Σ^∞_pre X` this is `(KD)(V) ≃ Σ^V X`.) -/
theorem Prespectrum.cylinderInclusion_comp_cylinderRetraction_homotopic
    (D : Prespectrum.{u, max u v} A) (V : A) :
    ((D.cylinderInclusion V).comp (D.cylinderRetraction.map V)).Homotopic
      (ContinuousMap.id _) := by
  have hr : ∀ p q : D.CylinderPre V, D.CylinderRel V p q → (fun s : I =>
      (Quot.mk (D.CylinderRel V) ⟨p.1, IndexingSet.IntervalNerve.toVertex p.1.2 p.2.1 s, p.2.2⟩ :
        D.cylinder.space V)) = fun s =>
      Quot.mk (D.CylinderRel V) ⟨q.1, IndexingSet.IntervalNerve.toVertex q.1.2 q.2.1 s, q.2.2⟩ := by
    rintro _ _ (⟨p, q, hp, hq⟩ | ⟨V₀, V₁, h₀₁, h₁, t, x, a, b, c, hc⟩)
    · exact funext fun s => Quot.sound (.base _ _ hp hq)
    · exact funext fun s => Quot.sound (.face V₀ V₁ h₀₁ h₁
        (IndexingSet.IntervalNerve.toVertex h₁ t s) x a b c hc)
  have hcont : Continuous fun p : I × D.cylinder.space V => Quot.lift _ hr p.2 p.1 := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    have hc : Continuous fun q : Σ i : {V₀ : A // V₀.1 ≤ V.1}, (A.IntervalNerve i.1 V ×
        D.space i.1 × OnePoint ↥(V.1 ⊓ i.1.1ᗮ)) × I => (Quot.mk (D.CylinderRel V)
          ⟨q.1, IndexingSet.IntervalNerve.toVertex q.1.2 q.2.1.1 q.2.2, q.2.1.2⟩ :
            D.cylinder.space V) :=
      continuous_sigma fun i => continuous_quot_mk.comp <| continuous_sigmaMk.comp <|
        ((IndexingSet.IntervalNerve.continuous_toVertex i.2).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_snd.comp continuous_fst)
    exact (hc.comp Homeomorph.sigmaProdDistrib.continuous).comp continuous_swap
  refine ⟨(ContinuousMap.Homotopy.mk ⟨_, hcont⟩ (fun y => ?_) (fun y => ?_)).symm⟩
  · induction y using Quot.ind with | mk q => ?_
    obtain ⟨⟨V₀, h⟩, t, x, a⟩ := q
    refine congrArg (fun z => Quot.mk (D.CylinderRel V) ⟨⟨V₀, h⟩, z, x, a⟩) ?_
    exact Subtype.ext (Subtype.ext (funext fun W => by
      simp [IndexingSet.IntervalNerve.toVertex]))
  · induction y using Quot.ind with | mk q => ?_
    obtain ⟨⟨V₀, h⟩, t, x, a⟩ := q
    have h1 : IndexingSet.IntervalNerve.toVertex h t 1 =
        (IndexingSet.IntervalNerve.vertex V).ofLE h :=
      Subtype.ext (Subtype.ext (funext fun W => by
        simp [IndexingSet.IntervalNerve.toVertex, IndexingSet.IntervalNerve.vertex,
          IndexingSet.IntervalNerve.ofLE]))
    show Quot.mk (D.CylinderRel V) ⟨⟨V₀, h⟩, IndexingSet.IntervalNerve.toVertex h t 1, x, a⟩ =
      D.cylinderInclusion V (D.structureMap V₀ V h (x, a))
    rw [h1]
    induction a using OnePoint.rec with
    | infty => exact Quot.sound (.base _ _ (Or.inr rfl) (Or.inl (D.structureMap_infty _ _ _ _)))
    | coe a => exact Prespectrum.cylinder_mk_vertex D V₀ V h x a

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- The complex `B` of a finite pair is compact. -/
private lemma Spectrum.FinitePairData.compactSpace {E E' : Spectrum.{u, v} A} {i : E ⟶ E'}
    (P : Spectrum.FinitePairData i) : CompactSpace P.space := by
  have hc : IsCompact (Set.univ : Set P.space) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Topology.RelCWComplex.FiniteDimensional.eventually_isEmpty_cell
        (C := (Set.univ : Set P.space)) (D := ∅))
    refine ((Finset.range N).isCompact_biUnion (f := fun n =>
      ⋃ j : Topology.RelCWComplex.cell (Set.univ : Set P.space) (D := ∅) n,
        Topology.RelCWComplex.closedCell (C := (Set.univ : Set P.space)) (D := ∅) n j)
      fun n _ => ?_).of_isClosed_subset isClosed_univ fun y _ => ?_
    · have := Topology.RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set P.space))
        (D := ∅) n
      exact isCompact_iUnion fun j => Topology.RelCWComplex.isCompact_closedCell
    · have hy := (Topology.CWComplex.union (C := (Set.univ : Set P.space))).symm ▸ Set.mem_univ y
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨n, j, hy⟩ := hy
      exact ⟨n, Finset.mem_range.2 (not_le.1 fun hn => (hN n hn).false j), j, hy⟩
  exact isCompact_univ_iff.1 hc

/-- The target `Σ^∞_q B` of a finite pair of spectra is a compact spectrum. -/
theorem Spectrum.isCompactDesuspension_of_finitePair {E E' : Spectrum.{u, v} 𝕌} {i : E ⟶ E'}
    (hi : Spectrum.finitePair i) : E'.IsCompactDesuspension := by
  obtain ⟨P⟩ := hi
  exact ⟨P.level, P.space, inferInstance, P.compactSpace, inferInstance, P.basepoint,
    P.target, ⟨P.targetIso⟩⟩

/-- The source `Σ^∞_q A` of a finite pair of spectra is a compact spectrum (`A` is closed in the
compact `B`). -/
theorem Spectrum.isCompactDesuspension_source_of_finitePair {E E' : Spectrum.{u, v} 𝕌}
    {i : E ⟶ E'} (hi : Spectrum.finitePair i) : E.IsCompactDesuspension := by
  obtain ⟨P⟩ := hi
  have := P.compactSpace
  have : CompactSpace P.subcomplex := isCompact_iff_compactSpace.1
    (Topology.RelCWComplex.Subcomplex.closed P.subcomplex).isCompact
  exact ⟨P.level, P.subcomplex, inferInstance, inferInstance, inferInstance,
    ⟨P.basepoint, P.basepoint_mem⟩, P.source, ⟨P.sourceIso⟩⟩

/-- `𝕃` applied to a finite pair of spectra is a finite pair of `𝕃`-spectra. -/
theorem Spectrum.finitePairAlgebra_free_map (𝕃 : Monad (Spectrum.{u, v} A))
    {E E' : Spectrum.{u, v} A} {i : E ⟶ E'} (hi : Spectrum.finitePair i) :
    Spectrum.finitePairAlgebra 𝕃 (𝕃.free.map i) :=
  MorphismProperty.map_mem_map _ _ _ hi

/-- The free `R`-module map `F_R i = R ∧_S (S ∧_𝕃 𝕃 i)` of a finite pair of spectra is a finite
pair of `R`-modules. -/
theorem LSmashStructure.finitePairRModule_free {𝕃 : Monad (Spectrum.{u, v} 𝕌)}
    (L : LSmashStructure 𝕃) (R : L.SAlgebra) {E E' : Spectrum.{u, v} 𝕌} {i : E ⟶ E'}
    (hi : Spectrum.finitePair i) :
    L.finitePairRModule R (L.smashRModuleMap R ((L.smash.obj L.sphere).map (𝕃.free.map i))) :=
  ⟨E, E', i, hi, ⟨Iso.refl _⟩⟩

/-- The target of a finite pair of `𝕃`-spectra is `𝕃K` for a compact spectrum `K`. -/
theorem Spectrum.exists_iso_free_of_finitePairAlgebra {𝕃 : Monad (Spectrum.{u, v} 𝕌)}
    {M M' : 𝕃.Algebra} {f : M ⟶ M'} (hf : Spectrum.finitePairAlgebra 𝕃 f) :
    ∃ K : Spectrum.{u, v} 𝕌, K.IsCompactDesuspension ∧ Nonempty (M' ≅ 𝕃.free.obj K) := by
  obtain ⟨E, E', i, hi, ⟨e⟩⟩ := hf
  exact ⟨E', Spectrum.isCompactDesuspension_of_finitePair hi, ⟨(Arrow.rightFunc.mapIso e).symm⟩⟩

/-- The target `F_R Σ^∞_q B` of a finite pair of `R`-modules is a compact `R`-module. -/
theorem LSmashStructure.isCompactRModule_of_finitePairRModule {𝕃 : Monad (Spectrum.{u, v} 𝕌)}
    (L : LSmashStructure 𝕃) (R : L.SAlgebra) {M M' : R.Mod} {f : M ⟶ M'}
    (hf : L.finitePairRModule R f) : L.IsCompactRModule R M' := by
  obtain ⟨E, E', i, hi, ⟨e⟩⟩ := hf
  exact ⟨E', Spectrum.isCompactDesuspension_of_finitePair hi, ⟨(Arrow.rightFunc.mapIso e).symm⟩⟩

end CoordinateFree

/-- `ω₁ = ℵ₁.ord` is `ℵ₀`-filtered. -/
theorem Ordinal.isFiltered_aleph0_ord_aleph_one :
    Ordinal.IsFiltered ℵ₀ (ℵ₁ : Cardinal.{u}).ord := by
  unfold Ordinal.IsFiltered
  rw [isRegular_aleph_one.cof_ord]
  exact aleph0_lt_aleph_one

/-- No ordinal below `ω₁` is `ℵ₀`-filtered, so `ω₁` is the smallest. -/
theorem Ordinal.not_isFiltered_aleph0_of_lt {α : Ordinal.{u}} (hα : α < (ℵ₁ : Cardinal.{u}).ord) :
    ¬ Ordinal.IsFiltered ℵ₀ α := by
  unfold Ordinal.IsFiltered
  rw [not_lt]
  exact (Ordinal.cof_le_card α).trans (lt_aleph_one_iff.1 (Cardinal.lt_ord.1 hα))

/-- For infinite `γ`, a `γ`-filtered ordinal is a limit ordinal. -/
theorem Ordinal.IsFiltered.isSuccLimit {γ : Cardinal.{u}} {α : Ordinal.{u}} (hγ : ℵ₀ ≤ γ)
    (h : Ordinal.IsFiltered γ α) : Order.IsSuccLimit α :=
  Ordinal.one_lt_cof_iff.1 (one_lt_aleph0.trans_le (hγ.trans h.le))

/-- `0` is not `γ`-filtered. -/
theorem Ordinal.not_isFiltered_zero (γ : Cardinal.{u}) : ¬ Ordinal.IsFiltered γ 0 := by
  simp [Ordinal.IsFiltered]
