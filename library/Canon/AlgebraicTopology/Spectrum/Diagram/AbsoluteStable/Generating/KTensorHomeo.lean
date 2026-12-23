import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.KMapSpaceHomeo
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Metrizable.Urysohn

universe u

open CategoryTheory PointedTop KTop KTopStar MonoidalCategory Topology

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace KTop

/-- A k-space times a compact Hausdorff space is a k-space: if `X` is compactly generated (by
compact Hausdorff spaces of universe `u`) and `K` is compact Hausdorff, then so is `X × K`. A
map `g` out of `X × K` that is continuous on every compact Hausdorff probe curries to
`X → C(K, Z)`, continuous on every probe `S → X` (its composite is the curry of `g` on the probe
`S × K`); `X` is a k-space, so the curried map is continuous, and it uncurries (`K` is locally
compact).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem uCompactlyGeneratedSpace_prod_compact (X K : Type u) [TopologicalSpace X]
    [TopologicalSpace K] [UCompactlyGeneratedSpace.{u} X] [CompactSpace K] [T2Space K] :
    UCompactlyGeneratedSpace.{u} (X × K) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ g hg => ?_
  have h1 : ∀ x : X, Continuous fun k : K => g (x, k) := fun x =>
    hg (CompHaus.of K) ⟨fun k => (x, k), by fun_prop⟩
  let G : X → C(K, Z) := fun x => ⟨fun k => g (x, k), h1 x⟩
  have hG : Continuous G := by
    refine continuous_from_uCompactlyGeneratedSpace G fun S v => ?_
    have h2 : Continuous fun p : S × K => g (v p.1, p.2) :=
      hg (CompHaus.of (S × K)) ⟨fun p => (v p.1, p.2), by fun_prop⟩
    exact (ContinuousMap.curry ⟨_, h2⟩).continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩

end KTop

namespace WSpace

namespace KWSpace

/-- Off the wedge, two points of the smash `X ∧ Y` (of `Top`) agree only if their
representatives do: `[a] = [b]` with `a` outside `X × {y₀} ∪ {x₀} × Y` forces `a = b`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smash_eq_of_not_wedge {X Y : Type} {x₀ : X} {y₀ : Y} {a b : X × Y}
    (ha : ¬(a.1 = x₀ ∨ a.2 = y₀)) (h : (Quot.mk _ a : SmashProduct x₀ y₀) = Quot.mk _ b) :
    a = b := by
  have key : ∀ a b : X × Y, Relation.EqvGen (fun p q : X × Y =>
      (p.1 = x₀ ∨ p.2 = y₀) ∧ (q.1 = x₀ ∨ q.2 = y₀)) a b →
      ((a.1 = x₀ ∨ a.2 = y₀) ↔ (b.1 = x₀ ∨ b.2 = y₀)) ∧ (¬(a.1 = x₀ ∨ a.2 = y₀) → a = b) := by
    intro a b hab
    induction hab with
    | rel a b h => exact ⟨iff_of_true h.1 h.2, fun h' => absurd h.1 h'⟩
    | refl a => exact ⟨Iff.rfl, fun _ => rfl⟩
    | symm a b _ ih => exact ⟨ih.1.symm, fun h' => (ih.2 fun h'' => h' (ih.1.1 h'')).symm⟩
    | trans a b c _ _ ih1 ih2 =>
      exact ⟨ih1.1.trans ih2.1, fun h' => (ih1.2 h').trans (ih2.2 fun h'' => h' (ih1.1.2 h''))⟩
  exact (key a b (Quot.eqvGen_exact h)).2 ha

/-- For a based space `Y` whose basepoint `y₀` is closed and a compact Hausdorff `K`, every
compact Hausdorff probe `p : S → Y ∧ K₊` of the smash of `Top` stays continuous into `kY ∧ K₊`
(the same points, `Y` replaced by its k-ification). Near a point off the basepoint, the first
coordinate of `p` is continuous into `kY` (it is a probe of `Y`) and the second is continuous,
because `(Y ∖ y₀) × K` is an open piece of `Y ∧ K₊`; near the basepoint, the tube lemma (`K₊`
compact) and the continuity of the first coordinate into `kY` suffice.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(printed p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_smash_kify_of_isClosed {Y : Type} [TopologicalSpace Y] {y₀ : Y}
    (hy : IsClosed {y₀}) {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (S : CompHaus.{0}) (p : C(S, SmashProduct y₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1}))) :
    Continuous fun s => (Quot.map (fun z : Y × (K ⊕ PUnit.{1}) => (toK z.1, z.2))
      (fun _ _ h => h) (p s) :
        SmashProduct (toK y₀ : WithGeneratedByTopology KTest.{0} Y)
          (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) := by
  have hw0 : ∀ (c : Y) (kc : K ⊕ PUnit.{1}), (c = y₀ ∨ kc = Sum.inr PUnit.unit) →
      Sum.elim (fun _ => c) (fun _ => y₀) kc = y₀ := by
    rintro c (kc | ⟨⟩) (h | h)
    · exact h
    · exact absurd h Sum.inl_ne_inr
    · rfl
    · rfl
  let π : SmashProduct y₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1}) → Y :=
    Quot.lift (fun z => Sum.elim (fun _ => z.1) (fun _ => y₀) z.2) (by
      rintro ⟨a, ka⟩ ⟨b, kb⟩ ⟨ha, hb⟩
      exact (hw0 a ka ha).trans (hw0 b kb hb).symm)
  have hπ : Continuous π := by
    refine continuous_quot_lift _ ?_
    have h0 : Continuous fun z : Y × K ⊕ Y × PUnit.{1} =>
        Sum.elim (fun w : Y × K => w.1) (fun _ => y₀) z :=
      continuous_sum_dom.2 ⟨continuous_fst, continuous_const⟩
    exact (h0.comp (Homeomorph.prodSumDistrib).continuous).congr fun z => by
      rcases z with ⟨a, k | k⟩ <;> rfl
  have : IsGeneratedBy KTest.{0} S := (KTop.isGeneratedBy_iff _).2 inferInstance
  have hF : Continuous fun s : S => (toK (π (p s)) : WithGeneratedByTopology KTest.{0} Y) :=
    (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} fun s => π (p s)).2
      (hπ.comp p.continuous)
  refine continuous_iff_continuousAt.2 fun s => ?_
  rw [ContinuousAt, tendsto_nhds]
  intro V hV hsV
  have hW : IsOpen (Quot.mk _ ⁻¹' V :
      Set (WithGeneratedByTopology KTest.{0} Y × (K ⊕ PUnit.{1}))) := hV
  obtain ⟨⟨y, k⟩, hs⟩ := Quot.exists_rep (p s)
  by_cases hw : y = y₀ ∨ k = Sum.inr PUnit.unit
  · have hwW : ∀ z : WithGeneratedByTopology KTest.{0} Y × (K ⊕ PUnit.{1}),
        (z.1 = toK y₀ ∨ z.2 = Sum.inr PUnit.unit) → z ∈ (Quot.mk _ ⁻¹' V) := fun z hz => by
      have he : (Quot.mk _ z : SmashProduct (toK y₀ : WithGeneratedByTopology KTest.{0} Y)
          (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) =
          Quot.map (fun z : Y × (K ⊕ PUnit.{1}) => (toK z.1, z.2)) (fun _ _ h => h) (p s) := by
        rw [← hs]
        exact Quot.sound ⟨hz, hw⟩
      show _ ∈ V
      rw [he]
      exact hsV
    obtain ⟨u, v, hu, -, hyu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ hW fun z hz => hwW z (Or.inl hz.1)
    have hFs : toK (π (p s)) ∈ u := by
      rw [← hs]
      show toK (Sum.elim (fun _ => y) (fun _ => y₀) k) ∈ u
      rw [hw0 y k hw]
      exact hyu rfl
    refine Filter.mem_of_superset ((hF.isOpen_preimage u hu).mem_nhds hFs) fun s' hs' => ?_
    obtain ⟨⟨y', k'⟩, hs''⟩ := Quot.exists_rep (p s')
    show Quot.map (fun z : Y × (K ⊕ PUnit.{1}) => (toK z.1, z.2)) (fun _ _ h => h) (p s') ∈ V
    rw [← hs'']
    rcases k' with k' | ⟨⟩
    · have h2 : toK (π (p s')) ∈ u := hs'
      rw [← hs''] at h2
      exact huv ⟨h2, hv (Set.mem_univ _)⟩
    · exact hwW _ (Or.inr rfl)
  · have hy0 : y ≠ y₀ := fun h => hw (Or.inl h)
    have hk : k ≠ Sum.inr PUnit.unit := fun h => hw (Or.inr h)
    have hmem : (toK y, k) ∈ (Quot.mk _ ⁻¹' V :
        Set (WithGeneratedByTopology KTest.{0} Y × (K ⊕ PUnit.{1}))) := by
      have h1 := hsV
      rw [← hs] at h1
      exact h1
    obtain ⟨u, v, hu, hv, hyu, hkv, huv⟩ := isOpen_prod_iff.1 hW (toK y) k hmem
    let U : Set (SmashProduct y₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) :=
      Quot.mk _ '' ({y₀}ᶜ ×ˢ (v ∩ {Sum.inr PUnit.unit}ᶜ))
    have hU : IsOpen U := by
      have he : (Quot.mk _ ⁻¹' U : Set (Y × (K ⊕ PUnit.{1}))) =
          {y₀}ᶜ ×ˢ (v ∩ {Sum.inr PUnit.unit}ᶜ) := by
        ext z
        constructor
        · rintro ⟨z', hz', hzz⟩
          have he' : z' = z := smash_eq_of_not_wedge (by
            rintro (h | h)
            · exact hz'.1 h
            · exact hz'.2.2 h) hzz
          exact he' ▸ hz'
        · intro hz
          exact ⟨z, hz, rfl⟩
      show IsOpen (Quot.mk _ ⁻¹' U : Set (Y × (K ⊕ PUnit.{1})))
      rw [he]
      exact hy.isOpen_compl.prod (hv.inter isClosed_singleton.isOpen_compl)
    have hsU : p s ∈ U := ⟨(y, k), ⟨hy0, hkv, hk⟩, hs⟩
    have hFs : toK (π (p s)) ∈ u := by
      rw [← hs]
      rcases k with k | ⟨⟩
      · exact hyu
      · exact absurd rfl hk
    refine Filter.mem_of_superset (Filter.inter_mem ((hU.preimage p.continuous).mem_nhds hsU)
      ((hF.isOpen_preimage u hu).mem_nhds hFs)) fun s' hs' => ?_
    obtain ⟨⟨⟨y', k'⟩, ⟨-, hk'v, hk'⟩, hs''⟩, hs'2⟩ := hs'
    show Quot.map (fun z : Y × (K ⊕ PUnit.{1}) => (toK z.1, z.2)) (fun _ _ h => h) (p s') ∈ V
    rw [← hs'']
    rcases k' with k' | ⟨⟩
    · have h2 : toK (π (p s')) ∈ u := hs'2
      rw [← hs''] at h2
      exact huv ⟨h2, hk'v⟩
    · exact absurd rfl hk'

/-- The based k-space `k(K₊)` of a compact Hausdorff space `K`: `K` with a disjoint basepoint
`+`, k-ified (it is already a k-space), based at `+`; the second variable of `smash_toTensor`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
abbrev kPlus (K : CompHaus.{0}) : KTopStar.Obj.{0} :=
  ofPt (kify (⟨K ⊕ PUnit.{1}, Sum.inr PUnit.unit⟩ : PointedTop.{0})) (toK (Sum.inr PUnit.unit))

/-- The comparison `k(X(C)) ∧ k(K₊) → k((X ∧ K₊)(C))` of `smash_toTensor`, written out:
`[x, k] ↦ toK (levelHomeo⁻¹ [x, k])`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def tensorSmashFun (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0}) :
    (((ofW X).smash (kPlus K)).toFunctor.obj C).right →
      ((ofW ((T.obj.obj X).obj K)).toFunctor.obj C).right := fun w =>
  toK ((T.levelHomeo X K C).symm
    (smashLift (A := (ofW X).toFunctor.obj C) (B := kPlus K)
      (fun x k => SmashProduct.mk (X.obj C).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1})
        (fromK (T := X.obj C) x) (fromK (T := K ⊕ PUnit.{1}) k))
      (SmashProduct.mk (X.obj C).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1}) (X.obj C).base
        (Sum.inr PUnit.unit))
      (fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)
      (fun _ => Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩) w))

/-- The inverse of the comparison, on points: `r ↦ [x, k]` for `levelHomeo r = [x, k]`, from
the k-ified level `k((X ∧ K₊)(C))` to the k-smash `k(X(C)) ∧ k(K₊)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def tensorSmashInv (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0}) :
    ((ofW ((T.obj.obj X).obj K)).toFunctor.obj C).right →
      (((ofW X).smash (kPlus K)).toFunctor.obj C).right := fun r =>
  Quot.lift (fun p : X.obj C × (K ⊕ PUnit.{1}) =>
      (smk (A := (ofW X).toFunctor.obj C) (B := kPlus K) (toK p.1) (toK p.2)))
    (fun p q h => by
      have key : ∀ z : X.obj C × (K ⊕ PUnit.{1}),
          (z.1 = (X.obj C).base ∨ z.2 = Sum.inr PUnit.unit) →
          smk (A := (ofW X).toFunctor.obj C) (B := kPlus K) (toK z.1) (toK z.2) =
            base (KTopStar.smash ((ofW X).toFunctor.obj C) (kPlus K)) := fun z hz => by
        rcases hz with hz | hz
        · exact (congrArg (fun a => smk (A := (ofW X).toFunctor.obj C) (B := kPlus K)
            (toK a) (toK z.2)) hz).trans (smk_base_left _)
        · exact (congrArg (fun b => smk (A := (ofW X).toFunctor.obj C) (B := kPlus K)
            (toK z.1) (toK b)) hz).trans (smk_base_right _)
      exact (key p h.1).trans (key q h.2).symm)
    ((T.levelHomeo X K C) (fromK r))

/-- The comparison is continuous (for every level).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49), on comparing the tensor `X ∧ K₊` with the levelwise smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_tensorSmashFun (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0}) :
    Continuous (tensorSmashFun T X K C) := by
  have h2 : Continuous fun x : WithGeneratedByTopology KTest.{0} (X.obj C) => fromK x :=
    WithGeneratedByTopology.continuous_equiv
  have hB : Continuous fun b : WithGeneratedByTopology KTest.{0} (K ⊕ PUnit.{1}) => fromK b :=
    WithGeneratedByTopology.continuous_equiv
  have h3 : Continuous fun z : Pr (kify (X.obj C)) (kify (K ⊕ PUnit.{1})) => fromP z :=
    WithGeneratedByTopology.continuous_equiv
  have h4 := (h2.comp (continuous_fst.comp h3)).prodMk (hB.comp (continuous_snd.comp h3))
  have h5 := (continuous_quot_mk (r := fun z z' : X.obj C × (K ⊕ PUnit.{1}) =>
    (z.1 = (X.obj C).base ∨ z.2 = Sum.inr PUnit.unit) ∧
      (z'.1 = (X.obj C).base ∨ z'.2 = Sum.inr PUnit.unit))).comp h4
  exact continuous_toK_comp _
    ((T.levelHomeo X K C).symm.continuous.comp (continuous_quot_lift _ h5))

/-- The inverse of the comparison is continuous when the level `X(C)` is a k-space or its
basepoint is closed. For a k-space level, `X(C) × K₊` is a k-space
(`KTop.uCompactlyGeneratedSpace_prod_compact`), so `(x, k) ↦ [x, k]` is continuous from the
product, hence from the smash of `Top`. For a closed basepoint, every compact Hausdorff probe of
the smash of `Top` is continuous into `k(X(C)) ∧ K₊` (`continuous_smash_kify_of_isClosed`), and
`k(X(C)) × K₊` is a k-space; so the inverse is continuous on the k-ification.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49), on comparing the tensor `X ∧ K₊` with the levelwise smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_tensorSmashInv (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0})
    (hC : UCompactlyGeneratedSpace.{0} (X.obj C) ∨ IsClosed {(X.obj C).base}) :
    Continuous (tensorSmashInv T X K C) := by
  have : IsGeneratedBy KTest.{0} (K ⊕ PUnit.{1}) := (KTop.isGeneratedBy_iff _).2 inferInstance
  have hk : Continuous (toK : K ⊕ PUnit.{1} → WithGeneratedByTopology KTest.{0} (K ⊕ PUnit.{1})) :=
    (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} id).2 continuous_id
  rcases hC with hC | hC
  · have : IsGeneratedBy KTest.{0} (X.obj C) := (KTop.isGeneratedBy_iff _).2 hC
    have : UCompactlyGeneratedSpace.{0} (X.obj C × (K ⊕ PUnit.{1})) :=
      uCompactlyGeneratedSpace_prod_compact _ _
    have : IsGeneratedBy KTest.{0} (X.obj C × (K ⊕ PUnit.{1})) :=
      (KTop.isGeneratedBy_iff _).2 this
    have hx : Continuous (toK : X.obj C → WithGeneratedByTopology KTest.{0} (X.obj C)) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} id).2 continuous_id
    have hp : Continuous fun p : X.obj C × (K ⊕ PUnit.{1}) =>
        toK (T := WithGeneratedByTopology KTest.{0} (X.obj C) ×
          WithGeneratedByTopology KTest.{0} (K ⊕ PUnit.{1})) (toK p.1, toK p.2) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0}
        (fun p : X.obj C × (K ⊕ PUnit.{1}) => (toK p.1, toK p.2))).2
        ((hx.comp continuous_fst).prodMk (hk.comp continuous_snd))
    exact (continuous_quot_lift _ (continuous_quot_mk.comp hp)).comp
      ((T.levelHomeo X K C).continuous.comp WithGeneratedByTopology.continuous_equiv)
  · have : UCompactlyGeneratedSpace.{0} (WithGeneratedByTopology KTest.{0} (X.obj C)) :=
      (KTop.isGeneratedBy_iff _).1 inferInstance
    have : UCompactlyGeneratedSpace.{0}
        (WithGeneratedByTopology KTest.{0} (X.obj C) × (K ⊕ PUnit.{1})) :=
      uCompactlyGeneratedSpace_prod_compact _ _
    have : IsGeneratedBy KTest.{0}
        (WithGeneratedByTopology KTest.{0} (X.obj C) × (K ⊕ PUnit.{1})) :=
      (KTop.isGeneratedBy_iff _).2 this
    have hp : Continuous fun z : WithGeneratedByTopology KTest.{0} (X.obj C) × (K ⊕ PUnit.{1}) =>
        toK (T := WithGeneratedByTopology KTest.{0} (X.obj C) ×
          WithGeneratedByTopology KTest.{0} (K ⊕ PUnit.{1})) (z.1, toK z.2) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0}
        (fun z : WithGeneratedByTopology KTest.{0} (X.obj C) × (K ⊕ PUnit.{1}) =>
          (z.1, toK z.2))).2 (continuous_fst.prodMk (hk.comp continuous_snd))
    let j : SmashProduct (toK (X.obj C).base : WithGeneratedByTopology KTest.{0} (X.obj C))
        (Sum.inr PUnit.unit : K ⊕ PUnit.{1}) →
        (((ofW X).smash (kPlus K)).toFunctor.obj C).right :=
      Quot.map (fun z : WithGeneratedByTopology KTest.{0} (X.obj C) × (K ⊕ PUnit.{1}) =>
        ofP (A := (ofW X).toFunctor.obj C |>.right) (B := (kPlus K).right) z.1 (toK z.2))
        (fun _ _ h => h)
    have hj : Continuous j := continuous_quot_lift _ (continuous_quot_mk.comp hp)
    refine continuous_comp_fromK (T := ((T.obj.obj X).obj K).obj C)
      (fun z => tensorSmashInv T X K C (toK z)) fun S g => ?_
    refine (hj.comp (continuous_smash_kify_of_isClosed hC S
      ⟨fun s => T.levelHomeo X K C (g s), (T.levelHomeo X K C).continuous.comp g.continuous⟩)).congr
      fun s => ?_
    show j (Quot.map _ _ (T.levelHomeo X K C (g s))) = tensorSmashInv T X K C (toK (g s))
    unfold tensorSmashInv
    show _ = Quot.lift _ _ ((T.levelHomeo X K C) (g s))
    generalize T.levelHomeo X K C (g s) = w
    induction w using Quot.ind
    rfl

/-- The comparison `k(X(C)) ∧ k(K₊) → k((X ∧ K₊)(C))` of `smash_toTensor` is a homeomorphism
when the level `X(C)` is a k-space or its basepoint is closed: `tensorSmashFun`, with inverse
`tensorSmashInv`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49), on comparing the tensor `X ∧ K₊` with the levelwise smash product; §1,
unnumbered (printed p. 7), on the based spaces and smash product used throughout.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def tensorSmashHomeo (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0})
    (hC : UCompactlyGeneratedSpace.{0} (X.obj C) ∨ IsClosed {(X.obj C).base}) :
    (((ofW X).smash (kPlus K)).toFunctor.obj C).right ≃ₜ
      ((ofW ((T.obj.obj X).obj K)).toFunctor.obj C).right where
  toFun := tensorSmashFun T X K C
  invFun := tensorSmashInv T X K C
  left_inv w := by
    refine smash_ind (fun a b => ?_) w
    exact congrArg (Quot.lift _ _) ((T.levelHomeo X K C).apply_symm_apply _)
  right_inv r := by
    show tensorSmashFun T X K C (tensorSmashInv T X K C r) = r
    unfold tensorSmashInv
    generalize hs : (T.levelHomeo X K C) (fromK r) = s
    revert hs
    induction s using Quot.ind
    intro hs
    exact (congrArg (fun s => toK ((T.levelHomeo X K C).symm s)) hs.symm).trans
      (congrArg toK ((T.levelHomeo X K C).symm_apply_apply (fromK r)))
  continuous_toFun := continuous_tensorSmashFun T X K C
  continuous_invFun := continuous_tensorSmashInv T X K C hC

/-- `tensorSmashHomeo` computes on `[x, k]`: it sends `[x, k]` to `toK (levelHomeo⁻¹ [x, k])`,
the point formula of `smash_toTensor`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49), on comparing the tensor `X ∧ K₊` with the levelwise smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem tensorSmashHomeo_smk (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0})
    (hC : UCompactlyGeneratedSpace.{0} (X.obj C) ∨ IsClosed {(X.obj C).base}) (x : X.obj C)
    (k : K ⊕ PUnit.{1}) :
    tensorSmashHomeo T X K C hC (smk (toK x) (toK k)) =
      toK ((T.levelHomeo X K C).symm (SmashProduct.mk _ _ x k)) :=
  rfl

/-- The standing `Tensor` is the `B = K₊` case of the tensor in based k-spaces on every level
that is a k-space or has a closed basepoint: for `T : Tensor`, a standing W-space `X`, a compact
Hausdorff `K` and such a level `C`, every map `c : k(X(C)) ∧ k(K₊) → k((X ∧ K₊)(C))` with the
point formula `c [x, k] = toK (levelHomeo⁻¹ [x, k])` of `smash_toTensor` is a homeomorphism (it
is `tensorSmashHomeo`). For a level that is neither, this is not decided here.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Remark 17.4
(printed p. 49), on comparing the tensor `X ∧ K₊` with the levelwise smash product; §1,
unnumbered (printed p. 7), on the based spaces and their smash product.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isHomeomorph_smash_toTensor (T : Tensor) (X : WT) (K : CompHaus.{0}) (C : FiniteCW.{0})
    (hC : UCompactlyGeneratedSpace.{0} (X.obj C) ∨ IsClosed {(X.obj C).base})
    (c : (((ofW X).smash (kPlus K)).toFunctor.obj C).right →
      ((ofW ((T.obj.obj X).obj K)).toFunctor.obj C).right)
    (hc : ∀ (x : X.obj C) (k : K ⊕ PUnit.{1}),
      c (smk (toK x) (toK k)) = toK ((T.levelHomeo X K C).symm (SmashProduct.mk _ _ x k))) :
    IsHomeomorph c := by
  have e : c = tensorSmashHomeo T X K C hC := funext fun w =>
    smash_ind (motive := fun w => c w = tensorSmashHomeo T X K C hC w)
      (fun a b => hc (fromK a) (fromK b)) w
  rw [e]
  exact (tensorSmashHomeo T X K C hC).isHomeomorph

/-- The spheres `Sⁿ = (ℝⁿ)⁺` are metrizable: the one-point compactification of `ℝⁿ` is
homeomorphic to the unit sphere of `ℝⁿ⁺¹` (Mathlib's `onePointEquivSphereOfFinrankEq`). This is
the case of spheres of the fact that finite CW complexes are metrizable.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), on the spaces used throughout.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem metrizableSpace_sphere_level (n : ℕ) :
    TopologicalSpace.MetrizableSpace ((MatrixGroupSpectrum.sphere ℝ).level n) :=
  (onePointEquivSphereOfFinrankEq (ι := Fin (n + 1)) (V := Fin n → ℝ)
    (by simp)).isEmbedding.metrizableSpace

/-- The based mapping space `W(Sᵐ, Sⁿ)` (compact-open topology) is a k-space: it is metrizable,
as a subspace of `C(Sᵐ, Sⁿ)` with `Sᵐ` compact and `Sⁿ` metrizable, hence sequential. These are
the levels of the represented W-spaces `W(Sᵐ, -)` at spheres.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7), on the spaces used throughout.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem uCompactlyGeneratedSpace_sphere_hom (m n : ℕ) :
    UCompactlyGeneratedSpace.{0}
      ((MatrixGroupSpectrum.sphere ℝ).level m ⟶ (MatrixGroupSpectrum.sphere ℝ).level n) := by
  have := metrizableSpace_sphere_level n
  have : CompactSpace ((MatrixGroupSpectrum.sphere ℝ).level m) :=
    inferInstanceAs (CompactSpace (OnePoint (Fin m → ℝ)))
  have : TopologicalSpace.MetrizableSpace
      ((MatrixGroupSpectrum.sphere ℝ).level m ⟶ (MatrixGroupSpectrum.sphere ℝ).level n) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  infer_instance

/-- A Hausdorff continuous image of a compact second countable space is second countable: for a
countable basis `b` of `M` and the countably many finite unions `U` of its members, the sets
`Z ∖ f(M ∖ U)` are open (`f` is closed) and form a basis of `Z` (each fibre `f⁻¹ z` is compact,
so it lies in such a `U` inside `f⁻¹ W`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (printed
p. 13), where this fact is used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem secondCountable_of_surjective {M Z : Type} [TopologicalSpace M] [TopologicalSpace Z]
    [CompactSpace M] [SecondCountableTopology M] [T2Space Z] (f : M → Z) (hf : Continuous f)
    (hs : Function.Surjective f) : SecondCountableTopology Z := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis M
  let B' : Set (Set M) := (fun t => ⋃₀ t) '' {t | t.Finite ∧ t ⊆ b}
  have hB'c : B'.Countable := (Set.countable_ofPred_finite_subset hbc).image _
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology
    (b := (fun U => (f '' Uᶜ)ᶜ) '' B')
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) (hB'c.image _)
  · rintro _ ⟨_, ⟨t, ⟨-, ht⟩, rfl⟩, rfl⟩
    have hU : IsOpen (⋃₀ t) := isOpen_sUnion fun s hs => hb.isOpen (ht hs)
    exact ((hU.isClosed_compl.isCompact.image hf).isClosed).isOpen_compl
  · intro z W hzW hW
    have hK : IsCompact (f ⁻¹' {z}) := (isClosed_singleton.preimage hf).isCompact
    have hO : IsOpen (f ⁻¹' W) := hW.preimage hf
    obtain ⟨t, ht, htfin, hKt⟩ := hK.elim_finite_subcover_image
      (b := {s | s ∈ b ∧ s ⊆ f ⁻¹' W}) (c := fun s => s) (fun s hs => hb.isOpen hs.1)
      (fun x hx => by
        have hxW : x ∈ f ⁻¹' W := by
          have hx' : f x = z := hx
          show f x ∈ W
          rw [hx']
          exact hzW
        obtain ⟨s, hsb, hxs, hsW⟩ := hb.exists_subset_of_mem_open hxW hO
        exact Set.mem_biUnion (x := s) ⟨hsb, hsW⟩ hxs)
    refine ⟨(f '' (⋃₀ t)ᶜ)ᶜ, ⟨⋃₀ t, ⟨t, ⟨htfin, fun s hs => (ht hs).1⟩, rfl⟩, rfl⟩, ?_, ?_⟩
    · rintro ⟨m, hm, hmz⟩
      obtain ⟨s, hst, hms⟩ := Set.mem_iUnion₂.1 (hKt (show m ∈ f ⁻¹' {z} from hmz))
      exact hm ⟨s, hst, hms⟩
    · intro y hy
      obtain ⟨m, rfl⟩ := hs y
      by_contra hyW
      refine hy ⟨m, ?_, rfl⟩
      rintro ⟨s, hst, hms⟩
      exact hyW ((ht hst).2 hms)

/-- A finite CW complex is compact and second countable: it is the image of the finite disjoint
union of the closed balls `Dⁿ` of its cells under the characteristic maps.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
where the finite CW complexes indexing `W` are used.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem compact_secondCountable_finiteCW (A : FiniteCW.{0}) :
    CompactSpace A.obj ∧ SecondCountableTopology A.obj := by
  obtain ⟨hT2, C, hC⟩ := A.property
  let M := Σ p : (Σ n, RelCWComplex.cell (Set.univ : Set A.obj) n),
    Metric.closedBall (0 : Fin p.1 → ℝ) 1
  have : ∀ n : ℕ, CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := fun n =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set A.obj) n) :=
    RelCWComplex.finite_cells_of_finite (C := Set.univ)
  let f : M → A.obj := fun q => RelCWComplex.map q.1.1 q.1.2 q.2.1
  have hf : Continuous f := continuous_sigma fun p =>
    (RelCWComplex.continuousOn p.1 p.2).domRestrict
  have hs : Function.Surjective f := fun y => by
    have hy : y ∈ ⋃ n, ⋃ j, RelCWComplex.closedCell (C := (Set.univ : Set A.obj)) n j := by
      rw [CWComplex.union]
      exact Set.mem_univ y
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
    obtain ⟨x, hx, rfl⟩ := hj
    exact ⟨⟨⟨n, j⟩, ⟨x, hx⟩⟩, rfl⟩
  have hc : CompactSpace A.obj :=
    ⟨by rw [← hs.range_eq]; exact isCompact_range hf⟩
  exact ⟨hc, secondCountable_of_surjective f hf hs⟩

/-- Every finite CW complex is metrizable: it is compact Hausdorff (so regular) and second
countable (`compact_secondCountable_finiteCW`), and Urysohn's metrization theorem applies.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem metrizableSpace_finiteCW (A : FiniteCW.{0}) : TopologicalSpace.MetrizableSpace A.obj := by
  obtain ⟨hc, hsc⟩ := compact_secondCountable_finiteCW A
  have : T2Space A.obj := A.property.1
  infer_instance

/-- The hom spaces `W(A, A')` (based maps, compact-open topology) are k-spaces: metrizable, as a
subspace of `C(A, A')` with `A` compact and `A'` metrizable (`metrizableSpace_finiteCW`), hence
sequential. So MMSS's hom spaces of `W` need no k-ification.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7), where `W` and its hom spaces of based maps are introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem uCompactlyGeneratedSpace_hom (A A' : FiniteCW.{0}) :
    UCompactlyGeneratedSpace.{0} (A.obj ⟶ A'.obj) := by
  have := metrizableSpace_finiteCW A'
  have := (compact_secondCountable_finiteCW A).1
  have : TopologicalSpace.MetrizableSpace (A.obj ⟶ A'.obj) :=
    Topology.IsEmbedding.subtypeVal.metrizableSpace
  infer_instance

/-- A W-space in based k-spaces whose levels are compact Hausdorff is a standing W-space (over
`Top`): the same levels and maps, and the evaluation `W(A, A') × X(A) → X(A')` is continuous on
the ordinary product, because that product is already a k-space (`W(A, A')` is a k-space,
`uCompactlyGeneratedSpace_hom`, and `X(A)` is compact Hausdorff,
`KTop.uCompactlyGeneratedSpace_prod_compact`), so it carries the k-product topology on which
`X`'s evaluation is continuous. A converse of `ofW` on compact Hausdorff levels.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7), the definition of `D`-spaces, with `D = W`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toWT (X : KWSpace) : WT where
  obj A := ⟨(X.toFunctor.obj A).right, base (X.toFunctor.obj A)⟩
  map g := ⟨⟨fun x => ap (X.toFunctor.map g).right x, (X.toFunctor.map g).right.hom.hom.continuous⟩,
    ap_base (X.toFunctor.map g)⟩
  map_id A := Subtype.ext (ContinuousMap.ext fun x => by
    show ap (X.toFunctor.map (𝟙 A)).right x = x
    rw [X.toFunctor.map_id]
    rfl)
  map_comp g g' := Subtype.ext (ContinuousMap.ext fun x => by
    show ap (X.toFunctor.map (g ≫ g')).right x =
      ap (X.toFunctor.map g').right (ap (X.toFunctor.map g).right x)
    rw [X.toFunctor.map_comp]
    rfl)
  continuous_map A A' T _ _ _ f hf := by
    have : UCompactlyGeneratedSpace.{0} (X.toFunctor.obj A).right :=
      (KTop.isGeneratedBy_iff _).1 (X.toFunctor.obj A).right.property
    have : IsGeneratedBy KTest.{0} ((X.toFunctor.obj A).right × T) :=
      (KTop.isGeneratedBy_iff _).2 (KTop.uCompactlyGeneratedSpace_prod_compact _ _)
    have : IsGeneratedBy KTest.{0} T := (KTop.isGeneratedBy_iff _).2 inferInstance
    have ht : Continuous fun t : T => toK (f t) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0} f).2
        (ofFamily _ hf fun t => (f t).2).continuous
    have hp : Continuous fun p : (X.toFunctor.obj A).right × T =>
        toK (T := WithGeneratedByTopology KTest.{0} (A.obj ⟶ A'.obj) × (X.toFunctor.obj A).right)
          (toK (f p.2), p.1) :=
      (IsGeneratedBy.equiv_symm_comp_continuous_iff KTest.{0}
        (fun p : (X.toFunctor.obj A).right × T => (toK (f p.2), p.1))).2
        ((ht.comp continuous_snd).prodMk continuous_fst)
    exact ((X.continuous_eval A A').comp hp).comp continuous_swap
  map_const A A' := Subtype.ext (ContinuousMap.ext fun x => by
    show ap (X.toFunctor.map (ObjectProperty.homMk (const A.obj A'.obj))).right x =
      base (X.toFunctor.obj A')
    rw [X.map_const]
    rfl)

/-- The round trip of `toWT` at a level: the level `k(X(A))` of `ofW (toWT X)` is the level `X(A)`
of `X` again, as based k-spaces (`X(A)` is already a k-space, so k-ifying it changes nothing):
`fromK` one way, `toK` the other.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toWTLevelIso (X : KWSpace) (A : FiniteCW.{0}) :
    (ofW (toWT X)).toFunctor.obj A ≅ X.toFunctor.obj A :=
  Under.isoMk
    { hom := KTop.mk (fun x => fromK x) WithGeneratedByTopology.continuous_equiv
      inv := KTop.mk (fun x => toK x) (continuous_toK_comp (A := (X.toFunctor.obj A).right)
        (fun x => x) continuous_id)
      hom_inv_id := hom_ext' fun _ => rfl
      inv_hom_id := hom_ext' fun _ => rfl }
    (hom_ext' fun _ => rfl)

/-- `toWT` is a converse of `ofW`: for a W-space `X` in based k-spaces with compact Hausdorff
levels, `ofW (toWT X) ≅ X` in the category of W-spaces in based k-spaces, levelwise
`toWTLevelIso` (natural, since the maps of both are those of `X`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 1.1
(p. 7).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def toWTIso (X : KWSpace) : ofW (toWT X) ≅ X :=
  InducedCategory.isoMk (NatIso.ofComponents (toWTLevelIso X) fun _ =>
    Under.UnderMorphism.ext (hom_ext' fun _ => rfl))

end KWSpace

end WSpace
