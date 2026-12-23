import Canon.Lemmas.ComplementaryLemmas.OperadOverL.OrdinaryProduct

/-!
# The universal property of the operations on a spectrum

A continuous map from a space `T` to the space `E_X[n]` of `n`-ary operations on a spectrum `X` is a
map `T → ℒ(n)` with a map of spectra `T ⋉ X^(n) → X`.

## Main definitions and results

* `ComplementaryLemmas.EndOperad.toFamily`: the map of spectra of a continuous map.
* `ComplementaryLemmas.EndOperad.continuous_iff_family`: for compactly generated `T`, all maps of spectra
  arise if the products of the levels of `X` are compactly generated.
-/

universe u

open CategoryTheory CoordinateFree FoundationalLemmas OnePoint Topology
open CoordinateFree.IndexingSet (imageLevel piLevel)

noncomputable section

namespace ComplementaryLemmas.EndOperad

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {X : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} {n : ℕ}

attribute [local instance] FoundationalLemmas.LinearIsometries.t2Space_linearIsometrySpace

theorem smashPowerMap_injective {f : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U}
    {Y Z : Prespectrum.{u, u} (IndexingSet.univ : IndexingSet U)} :
    Function.Injective (SmashPowerMap.map (f := f) (X := Y) (Y := Z)) := by
  rintro ⟨p, _, _⟩ ⟨q, _, _⟩ h
  obtain rfl : p = q := h
  rfl

/-- A set of operations is open if it is open in every family with compact Hausdorff parameters. -/
theorem isOpen_iff_family {S : Set (X.EndOperad n)} :
    IsOpen S ↔ ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T]
      (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
      (g : TwistedSmashPowerHom ξ X.obj X.obj),
        IsOpen {t | (⟨ξ t, g.hom t⟩ : X.EndOperad n) ∈ S} := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]
  refine ⟨fun h T _ _ _ ξ g => h T _ ‹_› ‹_› (fun t => ⟨ξ t, g.hom t⟩) ξ.continuous
    ⟨g, fun _ => rfl⟩, fun h T _ _ _ f hf ⟨g, hg⟩ => ?_⟩
  have e : f = fun t => ⟨(f t).1, g.hom t⟩ := funext fun t => by rw [hg t]; rfl
  rw [e]
  exact h T ⟨_, hf⟩ g

/-- A single operation as a family over a point. -/
def constFamily (p : X.EndOperad n) :
    TwistedSmashPowerHom (.const PUnit.{u + 1} p.1) X.obj X.obj where
  hom _ := p.2
  continuous_thom K _ V W hW := by
    obtain rfl | ⟨t, ht⟩ := K.eq_empty_or_nonempty
    · refine continuous_const.congr (f := fun _ => X.obj.base W) fun ⟨q, x⟩ => ?_
      induction q using OnePoint.rec with
      | infty => rfl
      | coe q => exact q.2.1.elim
    · let e : {q : PUnit.{u + 1} × W.1 // q.1 ∈ K ∧ (q.2 : U) ∈ (imageLevel p.1 V).1ᗮ} ≃ₜ
          ↥(W.1 ⊓ (imageLevel p.1 V).1ᗮ) :=
        { toFun q := ⟨q.1.2, q.1.2.2, q.2.2⟩
          invFun w := ⟨(t, ⟨w, w.2.1⟩), ht, w.2.2⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      refine ((X.obj.structureMap (imageLevel p.1 V) W (hW t ht)).continuous.comp
        (((p.2.map V _ rfl).continuous.comp continuous_snd).prodMk
          (e.onePointCongr.continuous.comp continuous_fst))).congr fun ⟨q, x⟩ => ?_
      induction q using OnePoint.rec with
      | infty => exact X.obj.structureMap_infty _ _ _ _
      | coe q => rfl

/-- A set of pairs of an operation and a point of a locally compact space is open if it is open in
every family with compact Hausdorff parameters. -/
theorem isOpen_prod_of_family {K : Type*} [TopologicalSpace K] [LocallyCompactSpace K]
    {O : Set (X.EndOperad n × K)} (hO : ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T]
      [T2Space T] (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))
      (g : TwistedSmashPowerHom ξ X.obj X.obj),
        IsOpen {z : T × K | ((⟨ξ z.1, g.hom z.1⟩ : X.EndOperad n), z.2) ∈ O}) : IsOpen O := by
  refine isOpen_iff_mem_nhds.2 fun ⟨p, k⟩ h => ?_
  have hk : {k' | (p, k') ∈ O} ∈ 𝓝 k :=
    ((hO PUnit _ (constFamily p)).preimage (Continuous.prodMk_right PUnit.unit)).mem_nhds h
  obtain ⟨N, hN, hNO, hNc⟩ := local_compact_nhds hk
  have ho : IsOpen {p' : X.EndOperad n | ∀ k' ∈ N, (p', k') ∈ O} :=
    isOpen_iff_family.2 fun T _ _ _ ξ g => isOpen_iff_eventually.2 fun t ht =>
      hNc.eventually_forall_of_forall_eventually
        fun k' hk' => (hO T ξ g).mem_nhds (x := (t, k')) (ht k' hk')
  exact Filter.mem_of_superset (prod_mem_nhds (ho.mem_nhds fun k' hk' => hNO hk') hN)
    fun ⟨p', k'⟩ ⟨h₁, h₂⟩ => h₁ k' h₂

/-- A map on a one-point compactification is continuous if the preimages of closed sets come from
closed sets in a compact space. -/
theorem continuous_onePoint_of_isClosed {B Z Y : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    [TopologicalSpace Y] [CompactSpace Z] {f : OnePoint B → Y} {κ : B → Z} (hκ : IsInducing κ)
    (h : ∀ D : Set Y, IsClosed D → ∃ R : Set Z, IsClosed R ∧
      (∀ b, κ b ∈ R ↔ f (OnePoint.some b) ∈ D) ∧ (f ∞ ∉ D → R ⊆ Set.range κ)) : Continuous f := by
  refine continuous_iff_isClosed.2 fun D hD => ?_
  obtain ⟨R, hR, e, hR'⟩ := h D hD
  have e' : OnePoint.some ⁻¹' (f ⁻¹' D) = κ ⁻¹' R := Set.ext fun b => (e b).symm
  by_cases hf : f ∞ ∈ D
  · exact (OnePoint.isClosed_iff_of_mem hf).2 (e' ▸ hR.preimage hκ.continuous)
  · exact (OnePoint.isClosed_iff_of_notMem hf).2
      (e' ▸ ⟨hR.preimage hκ.continuous, hκ.isCompact_preimage' hR.isCompact (hR' hf)⟩)

variable {P : Type*} [TopologicalSpace P] (V : Fin n → (IndexingSet.univ : IndexingSet U))
  (W : (IndexingSet.univ : IndexingSet U)) (x : C(P, ∀ i, X.obj.space (V i)))

/-- The operations `e`, points `p` of `P` and points `w` of the one-point compactification of `W`
such that `w` is orthogonal to the image of `V₁ ⊕ ⋯ ⊕ Vₙ` in `W` and `e` takes `(x p, w)` to `D`. -/
def values (D : Set (X.obj.space W)) : Set (X.EndOperad n × (P × OnePoint W.1)) :=
  {z | z.2.2.elim (X.obj.base W ∈ D) fun w => ∃ (hW : (imageLevel z.1.1 V).1 ≤ W.1)
    (hw : (w : U) ∈ (imageLevel z.1.1 V).1ᗮ), X.obj.structureMap _ W hW
      (z.1.2.map V _ rfl (x z.2.1), OnePoint.some ⟨w, w.2, hw⟩) ∈ D}

theorem isClosed_values [CompactSpace P] [T2Space P] {D : Set (X.obj.space W)} (hD : IsClosed D) :
    IsClosed (values V W x D) := by
  have : FiniteDimensional ℝ W.1 := W.2
  refine ⟨isOpen_prod_of_family fun T _ _ _ ξ g => ?_⟩
  suffices IsClosed {z : T × (P × OnePoint W.1) |
      ((⟨ξ z.1, g.hom z.1⟩ : X.EndOperad n), z.2) ∈ values V W x D} from this.isOpen_compl
  let T₀ : Set T := {t | (imageLevel (ξ t) V).1 ≤ W.1}
  have hT₀ : IsClosed T₀ := by
    have : FiniteDimensional ℝ (piLevel V).1 := (piLevel V).2
    have e : T₀ = ⋂ v : (piLevel V).1, {t | ξ t v.1 ∈ W.1} := by
      ext t
      simp only [Set.mem_iInter]
      exact ⟨fun h v => h ⟨v, v.2, rfl⟩, by rintro h _ ⟨v, hv, rfl⟩; exact h ⟨v, hv⟩⟩
    rw [e]
    exact isClosed_iInter fun v => W.1.closed_of_finiteDimensional.preimage
      ((continuous_linearIsometrySpace_apply_norm (U' := U) (piLevel V).1).comp
        (ξ.continuous.prodMk (continuous_const (y := v))))
  have hA := isClosed_complement ξ V W hT₀.isCompact
  let A := {q : T × W.1 // q.1 ∈ T₀ ∧ (q.2 : U) ∈ (imageLevel (ξ q.1) V).1ᗮ}
  have : LocallyCompactSpace A := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hι : Continuous (OnePoint.map (Subtype.val : A → T × W.1)) :=
    OnePoint.continuous_map continuous_subtype_val <| by
      rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
      exact hA.isClosedEmbedding_subtypeVal.tendsto_cocompact
  have hF := g.continuous_thom T₀ hT₀.isCompact V W fun _ h => h
  let J := OnePoint.join (Homeomorph.refl (T × W.1))
  have key := isClosedMap_snd_of_compactSpace _ ((isClosed_eq (hι.comp continuous_fst)
    (J.continuous.comp (((OnePoint.continuous_coe.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).inter
    (hD.preimage (hF.comp (continuous_fst.prodMk (x.continuous.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))))))
  convert key using 1
  ext ⟨t, p, w⟩
  constructor
  · intro h
    induction w using OnePoint.rec with
    | infty => exact ⟨(∞, t, p, ∞), ⟨(OnePoint.join_infty_right _ _).symm, h⟩, rfl⟩
    | coe w =>
      obtain ⟨hW, hw, h⟩ := h
      exact ⟨(OnePoint.some ⟨(t, w), hW, hw⟩, t, p, OnePoint.some w), ⟨rfl, h⟩, rfl⟩
  · rintro ⟨⟨q, z⟩, ⟨hq, h⟩, rfl⟩
    induction w using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact h
      | coe q => exact (OnePoint.coe_ne_infty _ (hq.trans (OnePoint.join_infty_right _ _))).elim
    | coe w =>
      induction q using OnePoint.rec with
      | infty => exact (OnePoint.infty_ne_coe _ hq).elim
      | coe q =>
        obtain ⟨⟨t', w'⟩, hW, hw⟩ := q
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (OnePoint.coe_injective hq)
        exact ⟨hW, hw, h⟩

/-- A continuous map from a space `T` to the space of operations is a map of spectra
`T ⋉ X^(n) → X`. -/
def toFamily {T : Type u} [TopologicalSpace T] {h : T → X.EndOperad n} (hh : Continuous h) :
    SmashFamily ⟨fun t => (h t).1, (Spectrum.EndOperad.proj X n).continuous.comp hh⟩
      (fun _ => X.obj) X.obj where
  map t V W hW := (h t).2.map V W hW
  map_base t := (h t).2.map_base
  map_structureMap t := (h t).2.map_structureMap
  continuous_map P _ _ _ t V W hW x := by
    refine continuous_onePoint_of_isClosed (κ := fun b => (b.1.1, OnePoint.some b.1.2))
      ((IsInducing.id.prodMap OnePoint.isOpenEmbedding_coe.isInducing).comp .subtypeVal)
      fun D hD => ⟨_, (isClosed_values V W x hD).preimage
        (((hh.comp t.continuous).comp continuous_fst).prodMk continuous_id),
        fun b => ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hW b.1.1, b.2, h⟩⟩, ?_⟩
    rintro hb ⟨p, w⟩ hz
    induction w using OnePoint.rec with
    | infty => exact (hb hz).elim
    | coe w =>
      obtain ⟨-, hw, -⟩ := hz
      exact ⟨⟨(p, w), hw⟩, rfl⟩

/-- For a compactly generated space `T` the continuous maps from `T` to the space of operations are
the maps of spectra `T ⋉ X^(n) → X`, if the products of the levels of `X` are compactly generated.
Over a universe they are if the levels are compactly generated and weak Hausdorff. -/
theorem continuous_iff_family [∀ V : Fin n → (IndexingSet.univ : IndexingSet U),
    UCompactlyGeneratedSpace.{u} (∀ i, X.obj.space (V i))] {T : Type u} [TopologicalSpace T]
    [UCompactlyGeneratedSpace.{u} T] {h : T → X.EndOperad n} :
    Continuous h ↔ ∃ (hc : Continuous fun t => (h t).1)
      (θ : SmashFamily ⟨fun t => (h t).1, hc⟩ (fun _ => X.obj) X.obj),
        ∀ t V W hW x, θ.map t V W hW x = (h t).2.map V W hW x := by
  refine ⟨fun hh => ⟨_, toFamily hh, fun _ _ _ _ _ => rfl⟩, fun ⟨hc, θ, hθ⟩ => ?_⟩
  refine continuous_from_uCompactlyGeneratedSpace _ fun K k => ?_
  let θ' : SmashFamily (ContinuousMap.comp ⟨fun t => (h t).1, hc⟩ k) (fun _ => X.obj) X.obj :=
    { map t := θ.map (k t)
      map_base t := θ.map_base (k t)
      map_structureMap t := θ.map_structureMap (k t)
      continuous_map P _ _ _ t := θ.continuous_map P (k.comp t) }
  refine continuous_def.2 fun O hO => ?_
  convert isOpen_iff_family.1 hO K _ θ'.toTwisted using 1
  ext t
  have e : θ'.toTwisted.hom t = (h (k t)).2 := smashPowerMap_injective <|
    funext fun V => funext fun W => funext fun hW => ContinuousMap.ext (hθ (k t) V W hW)
  rw [Set.mem_ofPred_eq, e]
  rfl

end ComplementaryLemmas.EndOperad
