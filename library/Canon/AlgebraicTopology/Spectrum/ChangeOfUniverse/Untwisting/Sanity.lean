import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Untwisting
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

universe u u' v w

open CategoryTheory OnePoint Module Topology

namespace CoordinateFree.UntwistingSanity

open IndexingSet (mapIsometry)

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {T : Type w} [TopologicalSpace T] (α : C(T, LinearIsometrySpace U U'))

/-- The zero subspace as a member of the indexing set of `U`. -/
def botIdx : IndexingSet.univ (U := U) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

/-- `A_{0,V'} = A` for every `V'`. -/
theorem isometryPullback_bot (V' : IndexingSet.univ (U := U')) :
    isometryPullback α botIdx V' = Set.univ :=
  Set.eq_univ_of_forall fun _ => by
    show Submodule.map _ ⊥ ≤ _
    rw [Submodule.map_bot]
    exact bot_le

/-- `A_{V,V'} = ∅` when `dim V' < dim V` (⸢`V` too large⸣). -/
theorem isometryPullback_eq_empty_of_finrank_lt {V : IndexingSet.univ (U := U)}
    {V' : IndexingSet.univ (U := U')} (hlt : finrank ℝ V'.1 < finrank ℝ V.1) :
    isometryPullback α V V' = ∅ :=
  Set.eq_empty_of_forall_notMem fun a ha => by
    have : FiniteDimensional ℝ V'.1 := V'.2
    have h1 := Submodule.finrank_mono ha
    have h2 := (Submodule.equivMapOfInjective _ (α a).toLinearIsometry.injective V.1).finrank_eq
    exact (h2.trans_le h1).not_gt hlt

/-- The fibre `V' ⊖ α(a)V` of `η(α)_{V,V'}` over `a ∈ A_{V,V'}` has dimension `dim V' - dim V`. -/
theorem finrank_isometryComplement {V : IndexingSet.univ (U := U)}
    {V' : IndexingSet.univ (U := U')} {a : T} (ha : a ∈ isometryPullback α V V') :
    finrank ℝ (isometryComplement α V V' a) + finrank ℝ V.1 = finrank ℝ V'.1 := by
  have : FiniteDimensional ℝ V'.1 := V'.2
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal ha
  have h3 : finrank ℝ (mapIsometry (α a).toLinearIsometry V).1 = finrank ℝ V.1 :=
    (Submodule.equivMapOfInjective _ (α a).toLinearIsometry.injective V.1).finrank_eq.symm
  unfold isometryComplement
  rw [inf_comm]
  omega

/-- Over `V = 0`, `η(α)_{0,V'}` is the trivial bundle `A × V'`. -/
theorem isometryComplementBundle_bot (V' : IndexingSet.univ (U := U')) :
    isometryComplementBundle α botIdx V' = {p | p.2 ∈ V'.1} :=
  Set.ext fun p => ⟨fun h => h.2.1, fun h => ⟨by rw [isometryPullback_bot]; trivial, h, by
    show _ ∈ (Submodule.map _ ⊥)ᗮ
    rw [Submodule.map_bot, Submodule.bot_orthogonal_eq_top]
    trivial⟩⟩

/-- `η(α)_{V,V'}` lies over `A_{V,V'}`: the projection of `E(η(α)_{V,V'})` is `A_{V,V'}`. -/
theorem image_fst_isometryComplementBundle (V : IndexingSet.univ (U := U))
    (V' : IndexingSet.univ (U := U')) :
    Prod.fst '' isometryComplementBundle α V V' = isometryPullback α V V' :=
  Set.ext fun a => ⟨fun ⟨_, hp, e⟩ => e ▸ hp.1, fun ha => ⟨(a, 0), ⟨ha, zero_mem _⟩, rfl⟩⟩

/-- `Tα_{V,V'}` is a single point when `A_{V,V'} = ∅`. -/
theorem isometryThomSpace_subsingleton {V : IndexingSet.univ (U := U)}
    {V' : IndexingSet.univ (U := U')} (h : isometryPullback α V V' = ∅) :
    Subsingleton (IsometryThomSpace α V V') := by
  have w : ∀ s : isometryThomCarrier α V V', s.1.1 = .inr () ∨ s.1.2 = ∞ := by
    rintro ⟨⟨a | ⟨⟩, p⟩, hs⟩
    · exact (Set.notMem_empty (a : T) (by rw [← h]; exact a.2)).elim
    · exact Or.inl rfl
  refine ⟨fun x y => ?_⟩
  induction x using Quot.ind with | mk s => ?_
  induction y using Quot.ind with | mk t => ?_
  exact Quot.sound ⟨w s, w t⟩

/-- `Tα_{V,V'}` has a point other than the basepoint when `A_{V,V'} ≠ ∅`. -/
theorem isometryThomSpace_nontrivial {V : IndexingSet.univ (U := U)}
    {V' : IndexingSet.univ (U := U')} {a : T} (ha : a ∈ isometryPullback α V V') :
    Nontrivial (IsometryThomSpace α V V') := by
  refine ⟨⟨IsometryThomSpace.base α V V', Quot.mk _
    ⟨(.inl ⟨a, ha⟩, ((0 : V'.1) : OnePoint V'.1)), ?_⟩, fun e => ?_⟩⟩
  · intro b v h₁ h₂
    cases Sum.inl_injective h₁
    cases coe_injective h₂
    exact ⟨ha, zero_mem _⟩
  · have h1 : Quot.lift (fun s : isometryThomCarrier α V V' => s.1.1 = .inr () ∨ s.1.2 = ∞)
        (fun s t hst => propext ⟨fun _ => hst.2, fun _ => hst.1⟩)
        (IsometryThomSpace.base α V V') := Or.inl rfl
    rw [e] at h1
    rcases h1 with h1 | h1
    · exact Sum.inl_ne_inr h1
    · exact coe_ne_infty _ h1

/-- The structure map of `𝒯αV` is `([a, v], w) ↦ [a, v + w]`. -/
theorem isometryThomPrespectrum_structureMap_coe (V : IndexingSet.univ (U := U))
    {V' W' : IndexingSet.univ (U := U')} (h : V'.1 ≤ W'.1) (a : isometryPullback α V V')
    (v : isometryComplement α V V' a) (x : ↥(W'.1 ⊓ V'.1ᗮ)) :
    (isometryThomPrespectrum α V).structureMap V' W' h
        (IsometryThomSpace.mk α a v, (x : OnePoint _)) =
      IsometryThomSpace.mk α (V' := W') ⟨a, le_trans a.2 h⟩
        ⟨(v : U') + x, add_mem (h v.2.1) x.2.1,
          add_mem v.2.2 (Submodule.orthogonal_le a.2 x.2.2)⟩ :=
  rfl

/-- Every level of `𝒯αV` below `dim V` is a point. -/
theorem isometryThomPrespectrum_space_subsingleton {V : IndexingSet.univ (U := U)}
    {V' : IndexingSet.univ (U := U')} (hlt : finrank ℝ V'.1 < finrank ℝ V.1) :
    Subsingleton ((isometryThomPrespectrum α V).space V') :=
  isometryThomSpace_subsingleton α (isometryPullback_eq_empty_of_finrank_lt α hlt)

/-- The transitivity map is `([a, v], x) ↦ [a, v + α(a)x]`. -/
theorem isometryThomTransition_map_coe {V W : IndexingSet.univ (U := U)} (h : V.1 ≤ W.1)
    (V' : IndexingSet.univ (U := U')) (a : isometryPullback α W V')
    (v : isometryComplement α W V' a) (x : ↥(W.1 ⊓ V.1ᗮ)) :
    (isometryThomTransition α V W h).map V' (IsometryThomSpace.mk α a v, (x : OnePoint _)) =
      IsometryThomSpace.mk α (V := V) ⟨a, (Submodule.map_mono h).trans a.2⟩
        ⟨(v : U') + α (a : T) (x : U), add_mem v.2.1 (a.2 (Submodule.mem_map_of_mem x.2.1)),
          add_mem (Submodule.orthogonal_le (Submodule.map_mono h) v.2.2) (by
            rintro _ ⟨y, hy, rfl⟩
            exact ((α a).toLinearIsometry.inner_map_map y x).trans
              (Submodule.inner_right_of_mem_orthogonal hy x.2.2))⟩ :=
  rfl

/-- For `V = W` the transitivity map `Σ⁰𝒯αV → 𝒯αV` is the identity. -/
theorem isometryThomTransition_self (V : IndexingSet.univ (U := U))
    (V' : IndexingSet.univ (U := U')) (y : (isometryThomPrespectrum α V).space V') :
    (isometryThomTransition α V V le_rfl).map V' (y, ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)) = y := by
  induction y using Quot.ind with | mk s => ?_
  obtain ⟨⟨z, p⟩, hs⟩ := s
  rcases z with a | ⟨⟩
  · induction p using OnePoint.rec with
    | infty => exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
    | coe v => exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl (congrArg OnePoint.some
        (Subtype.ext (show (v : U') + (α a).toLinearIsometry 0 = v by
          rw [map_zero, add_zero])))))
  · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- Maps out of `Mα_V` are determined by their composite with the unit. -/
theorem isometryThomSpectrum_hom_ext {V : IndexingSet.univ (U := U)} (M : IsometryThomSpectrum α V)
    {Y : Spectrum.{u', max w u'} (IndexingSet.univ (U := U'))} (f g : M.spectrum ⟶ Y)
    (h : M.unit ≫ f.hom = M.unit ≫ g.hom) : f = g :=
  (M.universal Y (M.unit ≫ f.hom)).unique rfl h.symm

/-- If `𝒯αV` is already a spectrum, it is its own spectrification `Mα_V`. -/
theorem isometryThomSpectrum_nonempty_of_isSpectrum {V : IndexingSet.univ (U := U)}
    (h : Prespectrum.IsSpectrum (isometryThomPrespectrum α V)) :
    Nonempty (IsometryThomSpectrum α V) :=
  ⟨⟨⟨_, h⟩, 𝟙 _, fun _ g => ⟨ObjectProperty.homMk g, Category.id_comp g, fun _ hf =>
    ObjectProperty.hom_ext _ ((Category.id_comp _).symm.trans hf)⟩⟩⟩

/-- In `Mα`, `ρ_{V,V}(η_V x, 0) = η_V x`. -/
theorem isometryThomFamily_rho_self (M : IsometryThomFamily α) (V : IndexingSet.univ (U := U))
    (V' : IndexingSet.univ (U := U')) (x : (isometryThomPrespectrum α V).space V') :
    (M.rho V V le_rfl).map V' ((M.spectrum V).unit.map V' x,
      ((0 : ↥(V.1 ⊓ V.1ᗮ)) : OnePoint _)) = (M.spectrum V).unit.map V' x := by
  rw [M.rho_unit, isometryThomTransition_self]

/-- Maps out of `ℰ ∧ E` are determined by their composites with the colimit legs. -/
theorem spectrumSmash_hom_ext {ℰ : SpectrumFamily.{u, u', v} U U'}
    {E : Spectrum.{u, v} (IndexingSet.univ (U := U))} (S : SpectrumFamily.SpectrumSmash ℰ E)
    {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (f g : S.spectrum ⟶ Y)
    (h : ∀ V V', (f.hom.map V').comp ((S.unit.map V).map V') =
      (g.hom.map V').comp ((S.unit.map V).map V')) : f = g := by
  let c : SpectrumFamily.SpectrumSmashHom ℰ E Y :=
    { map := fun V =>
        { map := fun V' => (f.hom.map V').comp ((S.unit.map V).map V')
          map_base_left := fun V' x => by
            simp only [ContinuousMap.comp_apply, SpacePairingHom.map_base_left,
              Prespectrum.Hom.map_base]
          map_base_right := fun V' e => by
            simp only [ContinuousMap.comp_apply, SpacePairingHom.map_base_right,
              Prespectrum.Hom.map_base]
          map_structureMap := fun V' W' h p x => by
            simp only [ContinuousMap.comp_apply, SpacePairingHom.map_structureMap,
              Prespectrum.Hom.map_structureMap] }
      map_rho := fun V W h V' e a x => by
        simp only [ContinuousMap.comp_apply, SpectrumFamily.SpectrumSmashHom.map_rho] }
  exact (S.universal Y c).unique (fun _ _ => rfl) fun V V' => (h V V').symm

/-- The legs of `ℰ ∧ E` are compatible with the comparison maps (EKMM (A.3.4)). -/
theorem spectrumSmash_unit_rho {ℰ : SpectrumFamily.{u, u', v} U U'}
    {E : Spectrum.{u, v} (IndexingSet.univ (U := U))} (S : SpectrumFamily.SpectrumSmash ℰ E)
    (V W : IndexingSet.univ (U := U)) (h : V.1 ≤ W.1) (V' : IndexingSet.univ (U := U'))
    (e : (ℰ.spectrum W).obj.space V') (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (x : E.obj.space V) :
    (S.unit.map V).map V' ((ℰ.rho V W h).map V' (e, a), x) =
      (S.unit.map W).map V' (e, E.obj.structureMap V W h (x, a)) :=
  S.unit.map_rho V W h V' e a x

/-- Degenerate case: if every level of every `ℰ_V` is a point, so is every level of `ℰ ∧ E` (the
constant cocone is then the only one, so the identity of `ℰ ∧ E` is the constant map). -/
theorem spectrumSmash_space_subsingleton {ℰ : SpectrumFamily.{u, u', v} U U'}
    {E : Spectrum.{u, v} (IndexingSet.univ (U := U))} (S : SpectrumFamily.SpectrumSmash ℰ E)
    (hℰ : ∀ V V', Subsingleton ((ℰ.spectrum V).obj.space V')) (V' : IndexingSet.univ (U := U')) :
    Subsingleton (S.spectrum.obj.space V') := by
  let c : SpectrumFamily.SpectrumSmashHom ℰ E S.spectrum :=
    { map := fun _ =>
        { map := fun Z => ContinuousMap.const _ (S.spectrum.obj.base Z)
          map_base_left := fun _ _ => rfl
          map_base_right := fun _ _ => rfl
          map_structureMap := fun Z Z' h p _ => (S.spectrum.obj.structureMap_base Z Z' h p.2).symm }
      map_rho := fun _ _ _ _ _ _ _ => rfl }
  have hc : ∀ V Z p, (S.unit.map V).map Z p = S.spectrum.obj.base Z := by
    rintro V Z ⟨e, x⟩
    obtain rfl := Subsingleton.elim e ((ℰ.spectrum V).obj.base Z)
    exact (S.unit.map V).map_base_left Z x
  have h1 := (S.universal S.spectrum c).unique (y₁ := 𝟙 S.spectrum)
    (y₂ := ObjectProperty.homMk (Prespectrum.constHom _ _))
    (fun V Z => ContinuousMap.ext fun p => hc V Z p) (fun _ _ => ContinuousMap.ext fun _ => rfl)
  refine ⟨fun x y => ?_⟩
  exact (congrArg (fun f => f.hom.map V' x) h1).trans (congrArg (fun f => f.hom.map V' y) h1).symm

/-- Computed case: over `U = 0` (a single index `V = 0`), the leg `ℰ_0 ∧ E_0 → ℰ ∧ E` has the
universal property of the smash product of `ℰ_0` with the space `E_0`, i.e.
`ℰ ∧ E ≅ ℰ_0 ∧ E_0`. -/
theorem spectrumSmash_universal_of_subsingleton [Subsingleton U]
    {ℰ : SpectrumFamily.{u, u', v} U U'} {E : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    (S : SpectrumFamily.SpectrumSmash ℰ E) (V : IndexingSet.univ (U := U))
    (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (g : SpacePairingHom (ℰ.spectrum V).obj (E.obj.base V) Y.obj) :
    ∃! f : S.spectrum ⟶ Y, ∀ V', (f.hom.map V').comp ((S.unit.map V).map V') = g.map V' := by
  have hU : ∀ W W' : IndexingSet.univ (U := U), W = W' := fun W W' =>
    Subtype.ext (Submodule.ext fun x => by simp only [Subsingleton.elim x 0, zero_mem])
  let c : SpectrumFamily.SpectrumSmashHom ℰ E Y :=
    { map := fun W => hU V W ▸ g
      map_rho := fun W₁ W₂ h Z e a x => by
        obtain rfl := hU V W₁
        obtain rfl := hU V W₂
        induction a using OnePoint.rec with
        | infty =>
          show g.map Z ((ℰ.rho V V h).map Z (e, ∞), x) =
            g.map Z (e, E.obj.structureMap V V h (x, ∞))
          rw [(ℰ.rho V V h).map_base_right, E.obj.structureMap_infty, g.map_base_left,
            g.map_base_right]
        | coe a =>
          obtain rfl : a = 0 := Subtype.ext (Subsingleton.elim _ _)
          show g.map Z ((ℰ.rho V V h).map Z (e, OnePoint.some 0), x) =
            g.map Z (e, E.obj.structureMap V V h (x, OnePoint.some 0))
          rw [ℰ.rho_self, E.obj.structureMap_self] }
  obtain ⟨f, hf, hu⟩ := S.universal Y c
  refine ⟨f, hf V, fun f' hf' => hu f' fun W Z => ?_⟩
  obtain rfl := hU V W
  exact hf' Z

/-- Maps into `F[A, Y)` are determined by their composites with the counit. -/
theorem twistedFunction_hom_ext {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))}
    (F : TwistedFunction α Y) {X : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    (f g : X ⟶ F.spectrum) (h : ∀ t, f.hom ≫ F.counit.hom t = g.hom ≫ F.counit.hom t) :
    f = g := by
  let c : TwistedHom α X.obj Y.obj :=
    { hom := fun t => f.hom ≫ F.counit.hom t
      continuous_thom := fun K hK V W hKW => (F.counit.continuous_thom K hK V W hKW).comp
        (continuous_fst.prodMk ((f.hom.map V).continuous.comp continuous_snd)) }
  exact (F.universal X c).unique (fun _ => rfl) fun t => (h t).symm

/-- For `A = {f}` a point, `F[{f}, Y) = f*Y`, with the identity as counit. -/
theorem twistedFunction_point (f : U →ₗᵢ[ℝ] U')
    (Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))) :
    ∃ F : TwistedFunction (ContinuousMap.const Unit (⟨f⟩ : LinearIsometrySpace U U')) Y,
      F.spectrum = (Spectrum.pullback f).obj Y := by
  refine ⟨⟨(Spectrum.pullback f).obj Y, ⟨fun _ => 𝟙 _, ?_⟩, fun X g =>
    ⟨ObjectProperty.homMk (g.hom ()), fun _ => Category.comp_id _, fun φ hφ =>
      ObjectProperty.hom_ext _ ((Category.comp_id _).symm.trans (hφ ()))⟩⟩, rfl⟩
  intro K hK V W hKW
  by_cases h0 : () ∈ K
  · let e : {p : Unit × W.1 // p.1 ∈ K ∧ (p.2 : U') ∈ (mapIsometry f V).1ᗮ} ≃ₜ
        ↥(W.1 ⊓ (mapIsometry f V).1ᗮ) :=
      { toFun := fun p => ⟨(p.1.2 : U'), p.1.2.2, p.2.2⟩
        invFun := fun d => ⟨((), ⟨d.1, d.2.1⟩), h0, d.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _
        continuous_invFun :=
          (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _ }
    refine ((Y.obj.structureMap _ W (hKW () h0)).continuous.comp (continuous_snd.prodMk
      ((Homeomorph.onePointCongr e).continuous.comp continuous_fst))).congr fun q => ?_
    obtain ⟨o, y⟩ := q
    induction o using OnePoint.rec with
    | infty => exact Y.obj.structureMap_infty _ _ _ y
    | coe p => rfl
  · have hK : ∀ o : OnePoint {p : Unit × W.1 // p.1 ∈ K ∧
        (p.2 : U') ∈ (mapIsometry f V).1ᗮ}, o = ∞ := fun o => by
      induction o using OnePoint.rec with
      | infty => rfl
      | coe p => exact absurd p.2.1 h0
    exact (continuous_const (y := Y.obj.base W)).congr fun q => by rw [hK q.1]; rfl

/-- Degenerate case: for `A = ∅`, `F[∅, Y)` is terminal (every map `∅ ⋉ X → Y` is vacuous). -/
theorem twistedFunction_terminal_of_isEmpty [IsEmpty T]
    {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (F : TwistedFunction α Y)
    (X : Spectrum.{u, v} (IndexingSet.univ (U := U))) :
    Nonempty (Unique (X ⟶ F.spectrum)) := by
  let g : TwistedHom α X.obj Y.obj :=
    { hom := fun t => isEmptyElim t
      continuous_thom := fun K _ V W _ => by
        refine (continuous_const (y := Y.obj.base W)).congr fun q => ?_
        rcases q with ⟨_ | p, q2⟩
        · rfl
        · exact isEmptyElim p.1.1 }
  obtain ⟨f, -, hu⟩ := F.universal X g
  exact ⟨{ default := f, uniq := fun f' => hu f' fun t => isEmptyElim t }⟩

/-- The levelwise product `X × Y` of two prespectra, `i_{V,W}((x, y), a) = (i(x, a), i(y, a))`. -/
def prespectrumProd {A : IndexingSet U} (X Y : Prespectrum.{u, v} A) : Prespectrum.{u, v} A where
  space V := X.space V × Y.space V
  base V := (X.base V, Y.base V)
  structureMap V W h :=
    ⟨fun p => (X.structureMap V W h (p.1.1, p.2), Y.structureMap V W h (p.1.2, p.2)),
      ((X.structureMap V W h).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).prodMk ((Y.structureMap V W h).continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
  structureMap_base V W h a :=
    Prod.ext (X.structureMap_base V W h a) (Y.structureMap_base V W h a)
  structureMap_infty V W h x :=
    Prod.ext (X.structureMap_infty V W h x.1) (Y.structureMap_infty V W h x.2)
  structureMap_self V x := Prod.ext (X.structureMap_self V x.1) (Y.structureMap_self V x.2)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b :=
    Prod.ext (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.1 a b)
      (Y.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x.2 a b)

/-- The levelwise product of two spectra is a spectrum (`Ω^{W-V}` commutes with products). -/
theorem prespectrumProd_isSpectrum {A : IndexingSet U} (X Y : Spectrum.{u, v} A) :
    (prespectrumProd X.obj Y.obj).IsSpectrum := fun V W h => by
  let eX := (X.property V W h).homeomorph
  let eY := (Y.property V W h).homeomorph
  let P := prespectrumProd X.obj Y.obj
  let p₁ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (P.base W) →
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.obj.base W) :=
    fun φ => ⟨ContinuousMap.fst.comp φ.1, congrArg Prod.fst φ.2⟩
  let p₂ : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (P.base W) →
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (Y.obj.base W) :=
    fun φ => ⟨ContinuousMap.snd.comp φ.1, congrArg Prod.snd φ.2⟩
  have hp₁ : Continuous p₁ :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  have hp₂ : Continuous p₂ :=
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _
  let e : P.space V ≃ₜ ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (P.base W) :=
    { toFun := P.adjointStructureMap V W h
      invFun := fun φ => (eX.symm (p₁ φ), eY.symm (p₂ φ))
      left_inv := fun x => Prod.ext (eX.symm_apply_apply x.1) (eY.symm_apply_apply x.2)
      right_inv := fun φ => Subtype.ext (ContinuousMap.ext fun a => Prod.ext
        (congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) (eX.apply_symm_apply (p₁ φ)))
        (congrArg (fun ψ : ContinuousMap.BasedMap _ _ => ψ.1 a) (eY.apply_symm_apply (p₂ φ))))
      continuous_toFun := (P.structureMap V W h).curry.continuous.subtype_mk _
      continuous_invFun :=
        (eX.symm.continuous.comp hp₁).prodMk (eY.symm.continuous.comp hp₂) }
  exact e.isHomeomorph

/-- The product spectrum `X × Y`. -/
def spectrumProd {A : IndexingSet U} (X Y : Spectrum.{u, v} A) : Spectrum.{u, v} A :=
  ⟨prespectrumProd X.obj Y.obj, prespectrumProd_isSpectrum X Y⟩

/-- The first projection `X × Y → X`. -/
def prodFst {A : IndexingSet U} (X Y : Prespectrum.{u, v} A) : prespectrumProd X Y ⟶ X :=
  ⟨fun _ => ContinuousMap.fst, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- The second projection `X × Y → Y`. -/
def prodSnd {A : IndexingSet U} (X Y : Prespectrum.{u, v} A) : prespectrumProd X Y ⟶ Y :=
  ⟨fun _ => ContinuousMap.snd, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- The pairing `Z → X × Y` of two maps. -/
def prodLift {A : IndexingSet U} {X Y Z : Prespectrum.{u, v} A} (a : Z ⟶ X) (b : Z ⟶ Y) :
    Z ⟶ prespectrumProd X Y :=
  ⟨fun V => (a.map V).prodMk (b.map V), fun V => Prod.ext (a.map_base V) (b.map_base V),
    fun V W h p => Prod.ext (a.map_structureMap V W h p) (b.map_structureMap V W h p)⟩

/-- Continuity of a map out of the Thom space over a two-point base `{true, false}`: the map is
`σ_b` over `b`, each `σ_b` continuous and sending `∞` to the basepoint. -/
theorem continuous_boolThom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Submodule ℝ E) (M : Bool → Submodule ℝ E) (K : Set Bool) {X Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Z] (z₀ : Z)
    (σ : ∀ b, b ∈ K → C(X × OnePoint ↥(W ⊓ (M b)ᗮ), Z)) (hσ : ∀ b hb x, σ b hb (x, ∞) = z₀) :
    Continuous fun q : OnePoint {p : Bool × W // p.1 ∈ K ∧ (p.2 : E) ∈ (M p.1)ᗮ} × X =>
      q.1.elim z₀ fun p => σ p.1.1 p.2.1 (q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩) := by
  set F := fun q : OnePoint {p : Bool × W // p.1 ∈ K ∧ (p.2 : E) ∈ (M p.1)ᗮ} × X =>
    q.1.elim z₀ fun p => σ p.1.1 p.2.1 (q.2, OnePoint.some ⟨p.1.2, p.1.2.2, p.2.2⟩)
  refine continuous_iff_continuousAt.2 fun ⟨q, x⟩ => ?_
  induction q using OnePoint.rec with
  | coe p =>
    obtain ⟨⟨b, w⟩, hb, hw⟩ := p
    refine ((isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).continuousAt_iff
      (x := ((⟨(b, w), hb, hw⟩ : {p : Bool × W // p.1 ∈ K ∧ (p.2 : E) ∈ (M p.1)ᗮ}), x))).1 ?_
    have hN : IsOpen {z : {p : Bool × W // p.1 ∈ K ∧ (p.2 : E) ∈ (M p.1)ᗮ} × X | z.1.1.1 = b} :=
      (isOpen_discrete {b}).preimage
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
    refine ContinuousOn.continuousAt ?_ (hN.mem_nhds rfl)
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((σ b hb).continuous.comp ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_coe.comp (((continuous_subtype_val.comp (continuous_snd.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))).subtype_mk
          (p := fun y => y ∈ W ⊓ (M b)ᗮ)) fun z =>
            Submodule.mem_inf.2 ⟨z.1.1.1.2.2, Eq.subst (motive := fun c => (z.1.1.1.2 : E) ∈ (M c)ᗮ)
              (show z.1.1.1.1 = b from z.2) z.1.1.2.2⟩)))).congr ?_
    rintro ⟨⟨⟨⟨b', w'⟩, hb', hw'⟩, x'⟩, hz⟩
    obtain rfl : b' = b := hz
    rfl
  | infty =>
    rw [ContinuousAt, Filter.tendsto_def]
    intro N hN
    have key : ∀ b, ∃ O ∈ 𝓝 x, ∃ C : Set ↥(W ⊓ (M b)ᗮ), IsCompact C ∧
        ∀ hb : b ∈ K, ∀ x' ∈ O, ∀ d ∉ C, σ b hb (x', OnePoint.some d) ∈ N := by
      intro b
      by_cases hb : b ∈ K
      · have h1 : σ b hb ⁻¹' N ∈ 𝓝 (x, (∞ : OnePoint ↥(W ⊓ (M b)ᗮ))) :=
          (σ b hb).continuous.continuousAt.preimage_mem_nhds (by rw [hσ]; exact hN)
        rw [nhds_prod_eq] at h1
        obtain ⟨O, hO, O', hO', hOO'⟩ := Filter.mem_prod_iff.1 h1
        obtain ⟨C, ⟨-, hC⟩, hCO'⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 hO'
        exact ⟨O, hO, C, hC, fun _ x' hx' d hd => hOO' ⟨hx', hCO' (Or.inl ⟨d, hd, rfl⟩)⟩⟩
      · exact ⟨Set.univ, Filter.univ_mem, ∅, isCompact_empty, fun hb' => absurd hb' hb⟩
    choose O hO C hC hOC using key
    let ι : ∀ b : K, ↥(W ⊓ (M b)ᗮ) → {p : Bool × W // p.1 ∈ K ∧ (p.2 : E) ∈ (M p.1)ᗮ} :=
      fun b d => ⟨(b.1, ⟨d, d.2.1⟩), b.2, d.2.2⟩
    have hCs : IsCompact (⋃ b : K, ι b '' C b) := isCompact_iUnion fun b =>
      (hC b).image ((continuous_const.prodMk (continuous_subtype_val.subtype_mk _)).subtype_mk _)
    refine Filter.mem_of_superset (prod_mem_nhds
      (OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hCs.isClosed, hCs⟩)
      (Filter.iInter_mem.2 hO)) ?_
    rintro ⟨q, x'⟩ ⟨hq, hx'⟩
    induction q using OnePoint.rec with
    | infty =>
      show F (∞, x') ∈ N
      exact mem_of_mem_nhds hN
    | coe p =>
      rcases hq with ⟨p', hp', e⟩ | e
      · obtain rfl := OnePoint.coe_injective e
        obtain ⟨⟨b, w⟩, hb, hw⟩ := p'
        exact hOC b hb x' (Set.mem_iInter.1 hx' b) ⟨w, w.2, hw⟩ fun hd =>
          hp' (Set.mem_iUnion.2 ⟨⟨b, hb⟩, ⟨w, w.2, hw⟩, hd, rfl⟩)
      · exact absurd e (coe_ne_infty _)

section Pair

variable (f g : U →ₗᵢ[ℝ] U') (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))

/-- The discrete two-point space `{f, g} = Bool` over `J(U, U')`: `true ↦ f`, `false ↦ g`. -/
def pairIsometries : C(Bool, LinearIsometrySpace U U') :=
  ⟨fun b => cond b ⟨f⟩ ⟨g⟩, continuous_of_discreteTopology⟩

/-- The product `f*Y × g*Y`, the twisted function spectrum of `{f, g}`. -/
noncomputable def pairSpectrum : Spectrum.{u, v} (IndexingSet.univ (U := U)) :=
  spectrumProd ((Spectrum.pullback f).obj Y) ((Spectrum.pullback g).obj Y)

/-- The counit at `b ∈ {f, g}`: the projection `f*Y × g*Y → b*Y`. -/
noncomputable def pairCounitHom :
    ∀ b, (pairSpectrum f g Y).obj ⟶ Y.obj.pullback ((pairIsometries f g) b).toLinearIsometry
  | true => prodFst _ _
  | false => prodSnd _ _

/-- `F[{f, g}, Y) = f*Y × g*Y` for the discrete two-point space `{f, g}` over `J(U, U')`, with
counit the two projections `f*Y × g*Y → b*Y` (`b ∈ {f, g}`). -/
noncomputable def pairTwistedFunction : TwistedFunction (pairIsometries f g) Y where
  spectrum := pairSpectrum f g Y
  counit :=
    { hom := pairCounitHom f g Y
      continuous_thom := fun K _ V W hK =>
        continuous_boolThom W.1
          (fun b => (mapIsometry ((pairIsometries f g) b).toLinearIsometry V).1) K
          (Y.obj.base W) (fun b hb => (Y.obj.structureMap _ W (hK b hb)).comp
            (((pairCounitHom f g Y b).map V).prodMap (ContinuousMap.id _)))
          fun _ _ _ => Y.obj.structureMap_infty _ _ _ _ }
  universal X k := by
    refine ⟨ObjectProperty.homMk (prodLift (k.hom true) (k.hom false)),
      fun b => by cases b <;> rfl, fun φ hφ => ObjectProperty.hom_ext _ ?_⟩
    exact Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => Prod.ext
      (congrArg (fun ψ => ψ.map V x) (hφ true)) (congrArg (fun ψ => ψ.map V x) (hφ false)))

/-- In `F[{f, g}, Y)` the counit at `f` is the first projection `f*Y × g*Y → f*Y`. -/
theorem pairTwistedFunction_counit_true (V : IndexingSet.univ (U := U))
    (x : (pairSpectrum f g Y).obj.space V) :
    ((pairTwistedFunction f g Y).counit.hom true).map V x = x.1 :=
  rfl

end Pair

/-- A map `A ⋉ X → Y` followed by a map of spectra `Y → Z`. -/
noncomputable def twistedHomComp {X : Prespectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y Z : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (g : TwistedHom α X Y.obj)
    (φ : Y ⟶ Z) : TwistedHom α X Z.obj where
  hom t := g.hom t ≫ ((Spectrum.pullback (α t).toLinearIsometry).map φ).hom
  continuous_thom K hK V W hKV := by
    refine ((φ.hom.map W).continuous.comp (g.continuous_thom K hK V W hKV)).congr fun q => ?_
    obtain ⟨q, x⟩ := q
    induction q using OnePoint.rec with
    | infty => exact φ.hom.map_base W
    | coe p => exact φ.hom.map_structureMap _ W _ _

/-- A map of prespectra `X' → X` followed by a map `A ⋉ X → Y`. -/
noncomputable def twistedHomPrecomp {X X' : Prespectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y : Prespectrum.{u', v} (IndexingSet.univ (U := U'))} (f : X' ⟶ X) (g : TwistedHom α X Y) :
    TwistedHom α X' Y where
  hom t := f ≫ g.hom t
  continuous_thom K hK V W hKW := (g.continuous_thom K hK V W hKW).comp
    (continuous_fst.prodMk ((f.map V).continuous.comp continuous_snd))

/-- Maps `A ⋉ X → Y` are determined by their maps `h_t`. -/
theorem twistedHom_ext {X : Prespectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y : Prespectrum.{u', v} (IndexingSet.univ (U := U'))} {g g' : TwistedHom α X Y}
    (h : ∀ t, g.hom t = g'.hom t) : g = g' := by
  obtain ⟨g, _⟩ := g
  obtain ⟨g', _⟩ := g'
  obtain rfl : g = g' := funext h
  rfl

/-- The bijection `S_{U'}(A ⋉ X, Y) ≅ {A ⋉ X → Y}`, `φ ↦ φ ∘ η`, over
`P : TwistedHalfSmash α X`. -/
noncomputable def twistedHalfSmashHomEquiv {X : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    (P : TwistedHalfSmash α X) (Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))) :
    (P.spectrum ⟶ Y) ≃ TwistedHom α X.obj Y.obj where
  toFun φ := twistedHomComp α P.unit φ
  invFun g := (P.universal Y g).exists.choose
  left_inv _ := (P.universal Y _).unique (P.universal Y _).exists.choose_spec fun _ _ => rfl
  right_inv g := twistedHom_ext α fun t => Prespectrum.Hom.ext
    (funext fun V => (P.universal Y g).exists.choose_spec t V)

/-- The bijection `S_U(X, F[A, Y)) ≅ {A ⋉ X → Y}`, `f ↦ ε ∘ (A ⋉ f)`, over
`F : TwistedFunction α Y`. -/
noncomputable def twistedFunctionHomEquiv {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))}
    (F : TwistedFunction α Y) (X : Spectrum.{u, v} (IndexingSet.univ (U := U))) :
    (X ⟶ F.spectrum) ≃ TwistedHom α X.obj Y.obj where
  toFun f := twistedHomPrecomp α f.hom F.counit
  invFun g := (F.universal X g).exists.choose
  left_inv _ := (F.universal X _).unique (F.universal X _).exists.choose_spec fun _ => rfl
  right_inv g := twistedHom_ext α fun t => (F.universal X g).exists.choose_spec t

/-- The adjunction bijection `θ : S_{U'}(A ⋉ X, Y) ≅ S_U(X, F[A, Y))`. -/
noncomputable def twistedAdjunctionEquiv {X : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (P : TwistedHalfSmash α X)
    (F : TwistedFunction α Y) : (P.spectrum ⟶ Y) ≃ (X ⟶ F.spectrum) :=
  (twistedHalfSmashHomEquiv α P Y).trans (twistedFunctionHomEquiv α F X).symm

/-- The map `A ⋉ X' → A ⋉ X` of a map `f : X' → X`, by the universal property of `A ⋉ X'`. -/
noncomputable def twistedHalfSmashMap {X X' : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    (P' : TwistedHalfSmash α X') (P : TwistedHalfSmash α X) (f : X' ⟶ X) :
    P'.spectrum ⟶ P.spectrum :=
  (twistedHalfSmashHomEquiv α P' P.spectrum).symm (twistedHomPrecomp α f.hom P.unit)

/-- The map `F[A, Y) → F[A, Y')` of a map `k : Y → Y'`, by the universal property of `F[A, Y')`. -/
noncomputable def twistedFunctionMap {Y Y' : Spectrum.{u', v} (IndexingSet.univ (U := U'))}
    (F : TwistedFunction α Y) (F' : TwistedFunction α Y') (k : Y ⟶ Y') :
    F.spectrum ⟶ F'.spectrum :=
  (twistedFunctionHomEquiv α F' F.spectrum).symm (twistedHomComp α F.counit k)

/-- Every map `A ⋉ X → Y` is `ε ∘ (A ⋉ f)` for the `f : X → F[A, Y)` that the bijection gives. -/
theorem twistedFunction_homEquiv_symm_counit {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))}
    (F : TwistedFunction α Y) (X : Spectrum.{u, v} (IndexingSet.univ (U := U)))
    (g : TwistedHom α X.obj Y.obj) (t : T) :
    ((twistedFunctionHomEquiv α F X).symm g).hom ≫ F.counit.hom t = g.hom t :=
  congrArg (fun k => TwistedHom.hom k t) ((twistedFunctionHomEquiv α F X).apply_symm_apply g)

/-- Every map `A ⋉ X → Y` is `φ ∘ η` for the `φ : A ⋉ X → Y` that the bijection gives. -/
theorem twistedHalfSmash_homEquiv_symm_unit {X : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    (P : TwistedHalfSmash α X) (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (g : TwistedHom α X.obj Y.obj) (t : T) (V : IndexingSet.univ (U := U)) :
    (((twistedHalfSmashHomEquiv α P Y).symm g).hom.map _).comp ((P.unit.hom t).map V) =
      (g.hom t).map V :=
  congrArg (fun k => (TwistedHom.hom k t).map V)
    ((twistedHalfSmashHomEquiv α P Y).apply_symm_apply g)

/-- The adjunction bijection is natural in `X`: for `f : X' → X`,
`θ(φ ∘ (A ⋉ f)) = θ(φ) ∘ f`. -/
theorem twistedAdjunctionEquiv_naturality_left {X X' : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (P : TwistedHalfSmash α X)
    (P' : TwistedHalfSmash α X') (F : TwistedFunction α Y) (f : X' ⟶ X) (φ : P.spectrum ⟶ Y) :
    twistedAdjunctionEquiv α P' F (twistedHalfSmashMap α P' P f ≫ φ) =
      f ≫ twistedAdjunctionEquiv α P F φ := by
  apply (twistedFunctionHomEquiv α F X').injective
  refine (Equiv.apply_symm_apply _ _).trans (twistedHom_ext α fun t => ?_)
  have e₁ : P'.unit.hom t ≫ ((Spectrum.pullback (α t).toLinearIsometry).map
      (twistedHalfSmashMap α P' P f)).hom = f.hom ≫ P.unit.hom t :=
    congrArg (fun k => TwistedHom.hom k t)
      ((twistedHalfSmashHomEquiv α P' P.spectrum).apply_symm_apply
        (twistedHomPrecomp α f.hom P.unit))
  have e₂ := twistedFunction_homEquiv_symm_counit α F X (twistedHalfSmashHomEquiv α P Y φ) t
  exact (congrArg (· ≫ ((Spectrum.pullback (α t).toLinearIsometry).map φ).hom) e₁).trans
    (congrArg (f.hom ≫ ·) e₂.symm)

/-- The adjunction bijection is natural in `Y`: for `k : Y → Y'`,
`θ(k ∘ φ) = F[A, k) ∘ θ(φ)`. -/
theorem twistedAdjunctionEquiv_naturality_right {X : Spectrum.{u, v} (IndexingSet.univ (U := U))}
    {Y Y' : Spectrum.{u', v} (IndexingSet.univ (U := U'))} (P : TwistedHalfSmash α X)
    (F : TwistedFunction α Y) (F' : TwistedFunction α Y') (k : Y ⟶ Y') (φ : P.spectrum ⟶ Y) :
    twistedAdjunctionEquiv α P F' (φ ≫ k) =
      twistedAdjunctionEquiv α P F φ ≫ twistedFunctionMap α F F' k := by
  apply (twistedFunctionHomEquiv α F' X).injective
  refine (Equiv.apply_symm_apply _ _).trans ?_
  refine twistedHom_ext α fun t => ?_
  have e₁ := twistedFunction_homEquiv_symm_counit α F' F.spectrum (twistedHomComp α F.counit k) t
  have e₂ := twistedFunction_homEquiv_symm_counit α F X (twistedHalfSmashHomEquiv α P Y φ) t
  exact ((congrArg (· ≫ ((Spectrum.pullback (α t).toLinearIsometry).map k).hom) e₂.symm).trans
    (Category.assoc _ _ _)).trans
      (congrArg ((twistedAdjunctionEquiv α P F φ).hom ≫ ·) e₁.symm)

/-- The functor `F[A, -)` of a choice of `F[A, Y)` for every `Y`. -/
noncomputable def twistedFunctionFunctor
    (F : ∀ Y : Spectrum.{u', v} (IndexingSet.univ (U := U')), TwistedFunction α Y) :
    Spectrum.{u', v} (IndexingSet.univ (U := U')) ⥤ Spectrum.{u, v} (IndexingSet.univ (U := U))
    where
  obj Y := (F Y).spectrum
  map k := twistedFunctionMap α (F _) (F _) k
  map_id Y := (twistedFunctionHomEquiv α (F Y) _).injective
    (((twistedFunctionHomEquiv α (F Y) _).apply_symm_apply _).trans
      (twistedHom_ext α fun _ => rfl))
  map_comp {Y Y' Y''} k l := (twistedFunctionHomEquiv α (F Y'') _).injective
    (((twistedFunctionHomEquiv α (F Y'') _).apply_symm_apply _).trans
      (twistedHom_ext α fun t =>
        ((congrArg ((twistedFunctionMap α (F Y) (F Y') k).hom ≫ ·)
          (twistedFunction_homEquiv_symm_counit α (F Y'') (F Y').spectrum
            (twistedHomComp α (F Y').counit l) t)).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((Spectrum.pullback (α t).toLinearIsometry).map l).hom)
              (twistedFunction_homEquiv_symm_counit α (F Y') (F Y).spectrum
                (twistedHomComp α (F Y).counit k) t)))).symm))

/-- Given `A ⋉ X` for every `X` and `F[A, Y)` for every `Y`, `A ⋉ (-)` is left adjoint to
`F[A, -)`, with the chosen objects as values: the adjunction of EKMM Proposition 2.3, with
the existence of the objects assumed. -/
theorem twistedFunction_isRightAdjoint
    (P : ∀ X : Spectrum.{u, v} (IndexingSet.univ (U := U)), TwistedHalfSmash α X)
    (F : ∀ Y : Spectrum.{u', v} (IndexingSet.univ (U := U')), TwistedFunction α Y) :
    ∃ (L : Spectrum.{u, v} (IndexingSet.univ (U := U)) ⥤
        Spectrum.{u', v} (IndexingSet.univ (U := U')))
      (R : Spectrum.{u', v} (IndexingSet.univ (U := U')) ⥤
        Spectrum.{u, v} (IndexingSet.univ (U := U))),
      Nonempty (L ⊣ R) ∧ (∀ X, L.obj X = (P X).spectrum) ∧ ∀ Y, R.obj Y = (F Y).spectrum :=
  ⟨Adjunction.leftAdjointOfEquiv (G := twistedFunctionFunctor α F)
      (fun X Y => twistedAdjunctionEquiv α (P X) (F Y))
      (fun X Y Y' k φ => twistedAdjunctionEquiv_naturality_right α (P X) (F Y) (F Y') k φ),
    twistedFunctionFunctor α F, ⟨Adjunction.adjunctionOfEquivLeft _ _⟩, fun _ => rfl,
    fun _ => rfl⟩

/-- On the two-point model `F[{f, g}, Y) = f*Y × g*Y`, the bijection sends a map
`{f, g} ⋉ X → Y` to the pair `X → f*Y × g*Y` of its two maps `X → f*Y`, `X → g*Y`. -/
theorem pairTwistedFunction_homEquiv_symm (f g : U →ₗᵢ[ℝ] U')
    (Y : Spectrum.{u', v} (IndexingSet.univ (U := U')))
    (X : Spectrum.{u, v} (IndexingSet.univ (U := U)))
    (k : TwistedHom (pairIsometries f g) X.obj Y.obj) :
    (twistedFunctionHomEquiv (pairIsometries f g) (pairTwistedFunction f g Y) X).symm k =
      ObjectProperty.homMk (prodLift (k.hom true) (k.hom false)) :=
  (Equiv.symm_apply_eq _).2 (twistedHom_ext _ fun b => by cases b <;> rfl)

end CoordinateFree.UntwistingSanity
