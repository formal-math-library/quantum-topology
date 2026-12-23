import Canon.AlgebraicTopology.Spectrum.Tame
import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u u' v w

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {U' : Type u'} [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
  {T : Type w} [TopologicalSpace T] (α : C(T, LinearIsometrySpace U U'))

open IndexingSet (mapIsometry)

/-- The space `A_{V,V'} = {a ∈ A | α(a)V ⊆ V'}`, the pullback of `α` along restriction to `V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-pullback-spaces-a-v-v-associated-to-a-map-a-u-u. -/
def isometryPullback (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) : Set T :=
  {a | (mapIsometry (α a).toLinearIsometry V).1 ≤ V'.1}

/-- The fibre `V' ⊖ α(a)V = V' ∩ (α(a)V)ᗮ` of `η(α)_{V,V'}` over `a`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-vector-bundle-v-v-over-a-v-v. -/
def isometryComplement (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) (a : T) :
    Submodule ℝ U' :=
  V'.1 ⊓ (mapIsometry (α a).toLinearIsometry V).1ᗮ

/-- The total space `E(η(α)_{V,V'}) = {(a, v') ∈ A_{V,V'} × V' | v' ⊥ α(a)V}` of the vector
bundle `η(α)_{V,V'}`, projection `(a, v') ↦ a`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-vector-bundle-v-v-over-a-v-v. -/
def isometryComplementBundle (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) :
    Set (T × U') :=
  {p | p.1 ∈ isometryPullback α V V' ∧ p.2 ∈ isometryComplement α V V' p.1}

/-- The fibrewise one-point compactification of `η(α)_{V,V'}` with a disjoint basepoint: the
`(x, p) ∈ (A_{V,V'} ⊔ *) × S^{V'}` with `(a, p) ∈ E(η)` whenever `x = a` and `p ≠ ∞`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18; May, A Concise Course in Algebraic Topology; Ranicki, Algebraic and Geometric Surgery,
Definition 5.18.
Catalogue: ht-con-the-thom-space-t-v-v. -/
def isometryThomCarrier (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) :
    Set ((isometryPullback α V V' ⊕ Unit) × OnePoint V'.1) :=
  {s | ∀ (a : isometryPullback α V V') (v : V'.1), s.1 = .inl a → s.2 = ↑v →
    ((a : T), (v : U')) ∈ isometryComplementBundle α V V'}

/-- The Thom space `Tα_{V,V'}` of `η(α)_{V,V'}`: the carrier modulo the wedge (the section at
infinity and the added basepoint); a single point when `A_{V,V'} = ∅`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-thom-space-t-v-v. -/
def IsometryThomSpace (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) :
    Type (max w u') :=
  Quot fun s t : isometryThomCarrier α V V' =>
    (s.1.1 = .inr () ∨ s.1.2 = ∞) ∧ (t.1.1 = .inr () ∨ t.1.2 = ∞)

/-- The quotient topology on `Tα_{V,V'}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-thom-space-t-v-v. -/
instance (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) :
    TopologicalSpace (IsometryThomSpace α V V') :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The basepoint of `Tα_{V,V'}`, the class of the wedge.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-thom-space-t-v-v. -/
def IsometryThomSpace.base (V : IndexingSet.univ (U := U)) (V' : IndexingSet.univ (U := U')) :
    IsometryThomSpace α V V' :=
  Quot.mk _ ⟨(.inr (), ∞), fun _ _ h => nomatch h⟩

/-- The point `[a, v]` of `Tα_{V,V'}` of `a ∈ A_{V,V'}` and `v` in the fibre `V' ⊖ α(a)V`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-thom-space-t-v-v. -/
def IsometryThomSpace.mk {V : IndexingSet.univ (U := U)} {V' : IndexingSet.univ (U := U')}
    (a : isometryPullback α V V') (v : isometryComplement α V V' a) : IsometryThomSpace α V V' :=
  Quot.mk _ ⟨(.inl a, ((⟨v, v.2.1⟩ : V'.1) : OnePoint V'.1)), fun b w h₁ h₂ => by
    cases Sum.inl_injective h₁
    cases coe_injective h₂
    exact ⟨a.2, v.2⟩⟩

/-- The based map `Tα_{V₁,V'₁} ∧ D⁺ → Tα_{V₂,V'₂}` of Thom spaces induced by a bundle map
`(a, v, w) ↦ (a, v + L(a, w))`, `L` fibrewise isometric with image orthogonal to the fibre.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.15; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition 18.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 6.15; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition 18.
Catalogue: ht-con-the-prespectrum-v-indexed-on-u. -/
def IsometryThomSpace.sumMap {V₁ V₂ : IndexingSet.univ (U := U)}
    {V'₁ V'₂ : IndexingSet.univ (U := U')} {D : Type*} [NormedAddCommGroup D] [ProperSpace D]
    (hA : isometryPullback α V₁ V'₁ ⊆ isometryPullback α V₂ V'₂) (hV : V'₁.1 ≤ V'₂.1)
    (L : C(isometryPullback α V₁ V'₁ × D, V'₂.1)) (hL : ∀ a w, ‖L (a, w)‖ = ‖w‖)
    (hη : ∀ (a : isometryPullback α V₁ V'₁) (v : V'₁.1) w,
      ((a : T), (v : U')) ∈ isometryComplementBundle α V₁ V'₁ → inner ℝ (v : U') (L (a, w)) = 0 ∧
        ((a : T), (v : U') + L (a, w)) ∈ isometryComplementBundle α V₂ V'₂) :
    C(IsometryThomSpace α V₁ V'₁ × OnePoint D, IsometryThomSpace α V₂ V'₂) := by
  have : FiniteDimensional ℝ V'₁.1 := V'₁.2
  let h : (isometryPullback α V₁ V'₁ ⊕ Unit) × OnePoint V'₁.1 × OnePoint D → OnePoint V'₂.1 :=
    fun z => z.1.elim (fun a => z.2.1.elim ∞ fun v => z.2.2.elim ∞ fun w =>
      ↑(Submodule.inclusion hV v + L (a, w))) fun _ => ∞
  let H : isometryThomCarrier α V₁ V'₁ × OnePoint D → OnePoint V'₂.1 :=
    fun z => h (z.1.1.1, z.1.1.2, z.2)
  have hπ : Continuous fun z : isometryThomCarrier α V₁ V'₁ × OnePoint D =>
      (z.1.1.1, z.1.1.2, z.2) := by fun_prop
  have hwedge : ∀ z : isometryThomCarrier α V₁ V'₁ × OnePoint D, (z.1.1.2 = ∞ ∨ z.2 = ∞) →
      ContinuousAt H z := by
    rintro ⟨⟨⟨x, p⟩, hs⟩, q⟩ hz
    have hz' : p = ∞ ∨ q = ∞ := hz
    have hval : H (⟨(x, p), hs⟩, q) = ∞ := by
      rcases x with a | ⟨⟩ <;> rcases hz' with rfl | rfl <;>
        first | rfl | (induction p using OnePoint.rec <;> rfl)
    rw [ContinuousAt, hval, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro K ⟨-, hK⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    have o₁ : IsOpen ((↑) '' Metric.closedBall (0 : V'₁.1) R : Set (OnePoint V'₁.1))ᶜ :=
      isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have o₂ : IsOpen ((↑) '' Metric.closedBall (0 : D) R : Set (OnePoint D))ᶜ :=
      isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    refine Filter.mem_of_superset (((o₁.preimage (continuous_snd.comp (continuous_subtype_val.comp
      continuous_fst))).union (o₂.preimage continuous_snd)).mem_nhds ?_) ?_
    · rcases hz' with rfl | rfl
      exacts [Or.inl fun ⟨_, _, e⟩ => coe_ne_infty _ e, Or.inr fun ⟨_, _, e⟩ => coe_ne_infty _ e]
    rintro ⟨⟨⟨x, p⟩, hs⟩, q⟩ hN
    rcases x with a | ⟨⟩
    · induction p using OnePoint.rec with
      | infty => exact Or.inr rfl
      | coe v => induction q using OnePoint.rec with
        | infty => exact Or.inr rfl
        | coe w =>
          refine Or.inl ⟨_, fun hk => ?_, rfl⟩
          have h1 : ‖(v : U') + L (a, w)‖ ≤ R := mem_closedBall_zero_iff.1 (hR hk)
          have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real (hη a v w (hs a v rfl rfl)).1
          have hL' : ‖(L (a, w) : U')‖ = ‖w‖ := hL a w
          have h0 := norm_nonneg ((v : U') + L (a, w))
          have h2 := norm_nonneg (v : U')
          have h3 := norm_nonneg w
          rcases hN with hN | hN
          · exact hN ⟨v, mem_closedBall_zero_iff.2 (show ‖(v : U')‖ ≤ R by nlinarith), rfl⟩
          · exact hN ⟨w, mem_closedBall_zero_iff.2 (by nlinarith), rfl⟩
    · exact Or.inr rfl
  have hH : Continuous H := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨⟨⟨x, p⟩, hs⟩, q⟩ := z
    rcases x with a | u
    · induction p using OnePoint.rec with
      | infty => exact hwedge _ (Or.inl rfl)
      | coe v => induction q using OnePoint.rec with
        | infty => exact hwedge _ (Or.inr rfl)
        | coe w =>
          refine ContinuousAt.comp (g := h) ?_ hπ.continuousAt
          refine ((IsOpenEmbedding.inl.prodMap (isOpenEmbedding_coe.prodMap
            isOpenEmbedding_coe)).continuousAt_iff (x := (a, v, w))).1 ?_
          exact (continuous_coe.comp (((Submodule.inclusion hV).continuous_of_finiteDimensional.comp
            (continuous_fst.comp continuous_snd)).add (L.continuous.comp
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).continuousAt
    · refine ContinuousAt.comp (g := h) ?_ hπ.continuousAt
      exact ((IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id).continuousAt_iff
        (x := (u, p, q))).1 (continuous_const (y := (∞ : OnePoint V'₂.1))).continuousAt
  let G : isometryThomCarrier α V₁ V'₁ × OnePoint D → isometryThomCarrier α V₂ V'₂ := fun z =>
    ⟨(z.1.1.1.map (Set.inclusion hA) id, H z), by
      obtain ⟨⟨⟨x, p⟩, hs⟩, q⟩ := z
      intro a₂ v₂ h₁ h₂
      rcases x with a | ⟨⟩
      · induction p using OnePoint.rec with
        | infty => exact absurd h₂ (infty_ne_coe _)
        | coe v => induction q using OnePoint.rec with
          | infty => exact absurd h₂ (infty_ne_coe _)
          | coe w =>
            cases Sum.inl_injective h₁
            cases coe_injective h₂
            exact (hη a v w (hs a v rfl rfl)).2
      · exact absurd h₁ Sum.inr_ne_inl⟩
  have hG : Continuous G := ((((continuous_inclusion hA).sumMap continuous_id).comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk hH).subtype_mk _
  have wG : ∀ (s : isometryThomCarrier α V₁ V'₁) (q : OnePoint D),
      (s.1.1 = .inr () ∨ s.1.2 = ∞) → ((G (s, q)).1.1 = .inr () ∨ (G (s, q)).1.2 = ∞) := by
    rintro ⟨⟨x, p⟩, hs⟩ q hw
    rcases x with a | ⟨⟩
    · obtain e | e := hw
      · exact absurd e Sum.inl_ne_inr
      · obtain rfl : p = ∞ := e
        exact Or.inr rfl
    · exact Or.inl rfl
  exact ⟨fun y => Quot.lift (fun s => Quot.mk _ (G (s, y.2)))
      (fun s t hst => Quot.sound ⟨wG s y.2 hst.1, wG t y.2 hst.2⟩) y.1,
      isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp hG)⟩

/-- The prespectrum `𝒯αV` over `U'`: `(𝒯αV)_{V'} = Tα_{V,V'}`, structure maps
`Σ^{W'-V'} Tα_{V,V'} → Tα_{V,W'}`, `((a, v), w) ↦ (a, v + w)`, from `η ⊕ (W' - V') ≅ η|`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-the-prespectrum-v-indexed-on-u. -/
def isometryThomPrespectrum (α : C(T, LinearIsometrySpace U U')) (V : IndexingSet.univ (U := U)) :
    Prespectrum.{u', max w u'} (IndexingSet.univ (U := U')) where
  space V' := IsometryThomSpace α V V'
  base V' := IsometryThomSpace.base α V V'
  structureMap V' W' h := by
    have : FiniteDimensional ℝ W'.1 := W'.2
    exact IsometryThomSpace.sumMap α (fun _ ha => le_trans ha h) h
      ⟨fun p => ⟨p.2.1, p.2.2.1⟩, (continuous_subtype_val.comp continuous_snd).subtype_mk _⟩
      (fun _ _ => rfl) fun a v w hv => ⟨Submodule.inner_right_of_mem_orthogonal v.2 w.2.2,
        le_trans a.2 h, add_mem (h v.2) w.2.1, add_mem hv.2.2 (Submodule.orthogonal_le a.2 w.2.2)⟩
  structureMap_base _ _ _ _ := rfl
  structureMap_infty V' W' h x := by
    induction x using Quot.ind with | mk s => ?_
    obtain ⟨⟨y, p⟩, hs⟩ := s
    rcases y with a | ⟨⟩ <;> induction p using OnePoint.rec <;>
      exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
  structureMap_self V' x := by
    induction x using Quot.ind with | mk s => ?_
    obtain ⟨⟨y, p⟩, hs⟩ := s
    rcases y with a | ⟨⟩
    · induction p using OnePoint.rec with
      | infty => exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
      | coe v => exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl
          (congrArg OnePoint.some (Subtype.ext (add_zero (v : U'))))))
    · exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    induction x using Quot.ind with | mk s => ?_
    obtain ⟨⟨y, p⟩, hs⟩ := s
    rcases y with c | ⟨⟩ <;> induction p using OnePoint.rec <;>
      first
      | exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
      | exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl
          (congrArg OnePoint.some (Subtype.ext (add_assoc _ _ _)))))

/-- The transitivity map `Σ^{W-V} 𝒯αW → 𝒯αV` (`V ⊆ W`), levelwise `Σ^{W-V} Tα_{W,V'} → Tα_{V,V'}`,
`((a, v), x) ↦ (a, v + α(a)x)`, from `η(α)_{W,V'} ⊕ (W - V) ≅ η(α)_{V,V'}|_{A_{W,V'}}`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18.
Catalogue: ht-con-transitivity-maps-w-v-w-v. -/
def isometryThomTransition (V W : IndexingSet.univ (U := U)) (h : V.1 ≤ W.1) :
    SpacePairingHom (isometryThomPrespectrum α W) (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ))
      (isometryThomPrespectrum α V) where
  map V' := by
    have : FiniteDimensional ℝ W.1 := W.2
    have hι : @Continuous ↥(W.1 ⊓ V.1ᗮ) U _ (colimitTopology U) Subtype.val :=
      continuous_iSup_rng (i := ⟨W.1 ⊓ V.1ᗮ, inferInstance⟩) continuous_coinduced_rng
    have hid : @Continuous U' U' (colimitTopology U') _ id :=
      continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val
    have hF : Continuous fun p : T × ↥(W.1 ⊓ V.1ᗮ) => (α p.1) (p.2 : U) := by
      have h₁ := (@ContinuousMap.continuous_postcomp ↥(W.1 ⊓ V.1ᗮ) U' U' _ (colimitTopology U') _
        (@ContinuousMap.mk U' U' (colimitTopology U') _ id hid)).comp
          ((@ContinuousMap.continuous_precomp ↥(W.1 ⊓ V.1ᗮ) U U' _
          (colimitTopology U) (colimitTopology U')
          (@ContinuousMap.mk ↥(W.1 ⊓ V.1ᗮ) U _ (colimitTopology U) Subtype.val hι)).comp
            ((continuous_induced_dom (f := LinearIsometrySpace.toContinuousMap)).comp
              α.continuous))
      exact continuous_eval.comp (h₁.prodMap continuous_id)
    exact IsometryThomSpace.sumMap α (fun _ ha => (Submodule.map_mono h).trans ha) le_rfl
      ⟨fun p => ⟨(α p.1) (p.2 : U), p.1.2 (Submodule.mem_map_of_mem p.2.2.1)⟩,
        (hF.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
      (fun a x => (α a).toLinearIsometry.norm_map (x : U)) fun a v x hv =>
        ⟨Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map_of_mem x.2.1) hv.2.2,
          (Submodule.map_mono h).trans a.2, add_mem v.2 (a.2 (Submodule.mem_map_of_mem x.2.1)),
          add_mem (Submodule.orthogonal_le (Submodule.map_mono h) hv.2.2) (by
            rintro _ ⟨y, hy, rfl⟩
            exact ((α a).toLinearIsometry.inner_map_map y x).trans
              (Submodule.inner_right_of_mem_orthogonal hy x.2.2))⟩
  map_base_left _ _ := rfl
  map_base_right V' x := by
    induction x using Quot.ind with | mk s => ?_
    obtain ⟨⟨y, p⟩, hs⟩ := s
    rcases y with a | ⟨⟩ <;> induction p using OnePoint.rec <;>
      exact Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩
  map_structureMap V' W' h' p x := by
    obtain ⟨e, c⟩ := p
    induction e using Quot.ind with | mk s => ?_
    obtain ⟨⟨y, q⟩, hs⟩ := s
    rcases y with a | ⟨⟩ <;> induction q using OnePoint.rec <;> induction c using OnePoint.rec <;>
      induction x using OnePoint.rec <;>
      first
      | exact Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
      | exact congrArg (Quot.mk _) (Subtype.ext (Prod.ext rfl
          (congrArg OnePoint.some (Subtype.ext (add_right_comm _ _ _)))))

/-- The spectrum `Mα_V = L(𝒯αV)`, recorded by its universal property: a spectrum with a map
`η : 𝒯αV → Mα_V` through which every map from `𝒯αV` to a spectrum factors uniquely.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18; Proposition 18; Mandell–May, Equivariant orthogonal spectra and S-modules.
Catalogue: ht-con-the-spectra-m-v-and-the-object-m. -/
structure IsometryThomSpectrum (V : IndexingSet.univ (U := U)) where
  /-- The spectrum `Mα_V`. -/
  spectrum : Spectrum.{u', max w u'} (IndexingSet.univ (U := U'))
  /-- The unit `η : 𝒯αV → Mα_V`. -/
  unit : isometryThomPrespectrum α V ⟶ spectrum.obj
  /-- Every map `𝒯αV → Y` to a spectrum factors uniquely through `η`. -/
  universal : ∀ (Y : Spectrum.{u', max w u'} (IndexingSet.univ (U := U')))
    (g : isometryThomPrespectrum α V ⟶ Y.obj), ∃! f : spectrum ⟶ Y, unit ≫ f.hom = g

/-- The object `Mα`: spectra `Mα_V` (`V ⊆ U`) with the maps `Σ^{W-V} Mα_W → Mα_V` obtained by
applying `L` to the transitivity maps, i.e. `ρ_{V,W} ∘ (η_W ∧ 1) = η_V ∘ (Σ^{W-V}𝒯αW → 𝒯αV)`.
That these are isomorphisms (so `Mα ∈ S(U'; U)`) is EKMM Proposition A.4.3.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, before Proposition
18; Proposition 18; Mandell–May, Equivariant orthogonal spectra and S-modules.
Catalogue: ht-con-the-spectra-m-v-and-the-object-m. -/
structure IsometryThomFamily where
  /-- The spectrum `Mα_V`. -/
  spectrum : ∀ V : IndexingSet.univ (U := U), IsometryThomSpectrum α V
  /-- The map `ρ_{V,W} : Σ^{W-V} Mα_W → Mα_V`. -/
  rho : ∀ V W : IndexingSet.univ (U := U), V.1 ≤ W.1 →
    SpacePairingHom (spectrum W).spectrum.obj (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (spectrum V).spectrum.obj
  /-- `ρ_{V,W}(η_W x, c) = η_V(t(x, c))`, `t` the transitivity map. -/
  rho_unit : ∀ V W h V' x c, (rho V W h).map V' ((spectrum W).unit.map V' x, c) =
    (spectrum V).unit.map V' ((isometryThomTransition α V W h).map V' (x, c))

namespace SpectrumFamily

/-- A map `ℰ ∧ E → Z`, `ℰ ∈ S(U'; U)`, `E` over `U`: maps `g_V : ℰ_V ∧ E_V → Z` forming a cocone
over the comparison maps `ℰ_V ∧ E_V ≅ ℰ_W ∧ S^{W-V} ∧ E_V → ℰ_W ∧ E_W`:
`g_V(ρ_{V,W}(e, a), x) = g_W(e, i_{V,W}(x, a))`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.3.5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, Definition before
Proposition 17.
Catalogue: ht-def-smash-product-of-a-twisted-object-with-a-spectrum-e. -/
@[ext]
structure SpectrumSmashHom (ℰ : SpectrumFamily.{u, u', v} U U')
    (E : Spectrum.{u, v} (IndexingSet.univ (U := U)))
    (Z : Spectrum.{u', v} (IndexingSet.univ (U := U'))) where
  /-- The map `g_V : (ℰ_V ∧ E_V)_pre → Z`. -/
  map : ∀ V, SpacePairingHom (ℰ.spectrum V).obj (E.obj.base V) Z.obj
  /-- Compatibility with the comparison maps (EKMM (A.3.4)). -/
  map_rho : ∀ V W (h : V.1 ≤ W.1) V' e a x, (map V).map V' ((ℰ.rho V W h).map V' (e, a), x) =
    (map W).map V' (e, E.obj.structureMap V W h (x, a))

/-- The *smash product* `ℰ ∧ E = colim_{V ⊆ U} ℰ_V ∧ E_V` over `U'`: a spectrum with a cocone
through which every cocone to a spectrum factors uniquely.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Definition A.3.5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, Definition before
Proposition 17.
Catalogue: ht-def-smash-product-of-a-twisted-object-with-a-spectrum-e. -/
structure SpectrumSmash (ℰ : SpectrumFamily.{u, u', v} U U')
    (E : Spectrum.{u, v} (IndexingSet.univ (U := U))) where
  /-- The spectrum `ℰ ∧ E`. -/
  spectrum : Spectrum.{u', v} (IndexingSet.univ (U := U'))
  /-- The colimit cocone. -/
  unit : SpectrumSmashHom ℰ E spectrum
  /-- Every cocone factors uniquely through `unit`. -/
  universal : ∀ (Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))) (g : SpectrumSmashHom ℰ E Y),
    ∃! f : spectrum ⟶ Y, ∀ V V', (f.hom.map V').comp ((unit.map V).map V') = (g.map V).map V'

end SpectrumFamily

/-- The *twisted function spectrum* `F[A, Y)` over `U`, `α : A → J(U, U')`, `Y` over `U'`: the
value at `Y` of the right adjoint of `A ⋉ (-)`, a spectrum with `ε : A ⋉ F[A, Y) → Y` such that
every `g : A ⋉ X → Y` is `ε ∘ (A ⋉ f)` for a unique `f : X → F[A, Y)`.
`A ⋉ (-)` enters only through `TwistedHom` (a map `A ⋉ X → Y`): no chosen `A ⋉ X` is needed;
wherever `A ⋉ X` exists, `S_{U'}(A ⋉ X, Y) ≅ S_U(X, F[A, Y))`, naturally in `X` and `Y`.
Here `A ⋉ X` is `TwistedHalfSmash α X`, itself universal over `TwistedHom`; its agreement with
EKMM's `Mα ∧ X` is not proved. Test spectra `X` lie at level `v`, like `Y`.
`U`, `U'` are any real inner product spaces (no universe hypothesis), spaces are topological
spaces (not compactly generated ones), and a map `A ⋉ X → Y` is asked to be continuous over
each compact `K ⊆ A` only. Not claimed: that `F[A, Y)` exists for every `A` and `Y` (the
source's Proposition 2.3).
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, Proposition 2.3.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §16, Proposition 19 and
the definition before it.
See more: Rezk, Notes on the Hopkins–Miller theorem, Proposition 10.5 (construction).
See more: Rezk, Notes on the Hopkins–Miller theorem, Proposition 10.5 (definition).
Catalogue: ht-def-twisted-function-spectrum. -/
structure TwistedFunction (Y : Spectrum.{u', v} (IndexingSet.univ (U := U'))) where
  /-- The spectrum `F[A, Y)`. -/
  spectrum : Spectrum.{u, v} (IndexingSet.univ (U := U))
  /-- The counit `ε : A ⋉ F[A, Y) → Y`. -/
  counit : TwistedHom α spectrum.obj Y.obj
  /-- Every `g : A ⋉ X → Y` is `ε ∘ (A ⋉ f)` for a unique `f`. -/
  universal : ∀ (X : Spectrum.{u, v} (IndexingSet.univ (U := U))) (g : TwistedHom α X.obj Y.obj),
    ∃! f : X ⟶ spectrum, ∀ t, f.hom ≫ counit.hom t = g.hom t

end CoordinateFree
