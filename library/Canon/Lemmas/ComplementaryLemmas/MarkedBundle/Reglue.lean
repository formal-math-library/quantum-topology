/-
Principal bundles glued anew from local sections of a given one.
-/
import Canon.Lemmas.Topology.FiberBundle.CrossingDisc
import Canon.Lemmas.Topology.FiberBundle.TwistedAlong

/-!
# Gluing a principal bundle anew

Local sections of a principal bundle that need not be continuous, but differ by continuous maps
into the group, are the continuous sections of another principal bundle.  So a bundle can be cut
open along a closed subset of its base and glued together again by a map into the group.

## Main results

* `PrincipalBundle.exists_of_sections`: the bundle with given continuous local sections.
* `PrincipalBundle.exists_reglue`: the bundle glued anew along a closed subset of the base.
-/

open Bundle MulOpposite Set Topology

universe u v w w'

namespace PrincipalBundle

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {B : Type u}
  [TopologicalSpace B] (P : PrincipalBundle.{w} G B)

/-- Local sections `s i` over open sets that cover the base, continuous or not, which differ by
continuous maps into the group, are continuous in a principal bundle of their own: it has an
equivariant bijection to `P` over the base. -/
theorem exists_of_sections {ι : Type*} {U : ι → Set B} (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i) {s : ι → B → P.E} (hs : ∀ i, ∀ b ∈ U i, P.proj (s i b) = b)
    (hd : ∀ i j, ∃ d : B → G, ContinuousOn d (U i ∩ U j) ∧
      ∀ b ∈ U i ∩ U j, op (d b) • s j b = s i b) :
    ∃ (P' : PrincipalBundle.{max u v} G B) (Φ : P'.E ≃ P.E), (∀ q, P.proj (Φ q) = P'.proj q) ∧
      (∀ (g : G) q, Φ (op g • q) = op g • Φ q) ∧
      ∀ i, ContinuousOn (fun b => Φ.symm (s i b)) (U i) := by
  choose d hdc hd using hd
  choose a ha using hcov
  have key : ∀ i j b, b ∈ U i → b ∈ U j → ∀ g : G, op (d i j b * g) • s j b = op g • s i b := by
    intro i j b hi hj g
    rw [op_mul, mul_smul, hd i j b ⟨hi, hj⟩]
  have inj : ∀ i b, Function.Injective fun g : G => op g • s i b :=
    fun i b => P.smul_left_injective (s i b)
  let Z : FiberBundleCore ι B G :=
    { baseSet := U
      isOpen_baseSet := hU
      indexAt := a
      mem_baseSet_at := ha
      coordChange := fun i j b g => d i j b * g
      coordChange_self := fun i b hb g => inj i b (key i i b hb hb g)
      continuousOn_coordChange := fun i j =>
        ((hdc i j).comp continuousOn_fst fun q hq => hq.1).mul continuousOn_snd
      coordChange_comp := fun i j k b hb g => inj k b <| by
        simp only [key j k b hb.1.2 hb.2, key i j b hb.1.1 hb.1.2, key i k b hb.1.1 hb.2] }
  have hp : ∀ (b : B) (g : G), P.proj (op g • s (a b) b) = b :=
    fun b g => (P.proj_smul _ _).trans (hs _ b (ha b))
  let Φ : Z.TotalSpace ≃ P.E := .ofBijective (fun q => op (show G from q.2) • s (a q.1) q.1) <| by
    refine ⟨fun q q' h => ?_, fun p => ?_⟩
    · obtain ⟨b, g⟩ := q
      obtain ⟨b', g'⟩ := q'
      obtain rfl : b = b' := by
        have h1 := congrArg P.proj h
        rwa [hp, hp] at h1
      exact congrArg (TotalSpace.mk b) (inj _ b h)
    · obtain ⟨g, hg⟩ := P.exists_smul_eq (hs (a (P.proj p)) _ (ha (P.proj p)))
      exact ⟨⟨P.proj p, g⟩, hg⟩
  refine ⟨Z.principalBundle fun i j b v g => (mul_assoc _ _ _).symm, Φ, fun q => hp _ _,
    fun g q => mul_smul (op g) (op (show G from q.2)) (s (a q.1) q.1), fun i => ?_⟩
  refine ContinuousOn.congr (f := fun b => (Z.localTriv i).toOpenPartialHomeomorph.symm (b, 1))
    ?_ fun b hb => Φ.symm_apply_eq.2 ?_
  · exact (Z.localTriv i).toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun b hb =>
        (Z.localTriv i).mem_target.2 hb
  · exact ((key i (a b) b hb (ha b) 1).trans (by rw [op_one, one_smul])).symm

variable {P}

/-- An equivariant map between the total spaces of principal bundles is continuous over an open set
if it carries a continuous section over this set to a continuous map. -/
theorem continuousOn_of_section {B' : Type*} [TopologicalSpace B'] {P' : PrincipalBundle.{w'} G B'}
    {Φ : P.E → P'.E} (hΦ : ∀ (g : G) q, Φ (op g • q) = op g • Φ q) {W : Set B} {s : B → P.E}
    (hs : ContinuousOn s W) (hp : ∀ b ∈ W, P.proj (s b) = b)
    (hc : ContinuousOn (fun b => Φ (s b)) W) : ContinuousOn Φ (P.proj ⁻¹' W) := by
  have h1 : MapsTo P.proj (P.proj ⁻¹' W) W := fun _ h => h
  obtain ⟨d, hdc, hd⟩ := P.exists_continuousOn_smul_eq
    (hs.comp P.continuous_proj.continuousOn h1) continuousOn_id fun q hq => hp _ hq
  refine ContinuousOn.congr ((continuous_op.comp_continuousOn hdc).smul
    (hc.comp P.continuous_proj.continuousOn h1)) fun q hq => ?_
  exact (congrArg Φ (hd q hq)).symm.trans (hΦ _ _)

omit [IsTopologicalGroup G] in
/-- A bijection of the total spaces over the base that is a homeomorphism off a closed subset
carries open embeddings off this subset to open embeddings. -/
theorem isOpenEmbedding_symm_comp {P' : PrincipalBundle.{w'} G B} {Φ : P'.E ≃ P.E} {L : Set B}
    (hL : IsClosed L) (h1 : ∀ q, P.proj (Φ q) = P'.proj q)
    (h2 : ContinuousOn Φ (P'.proj ⁻¹' Lᶜ)) (h3 : ContinuousOn Φ.symm (P.proj ⁻¹' Lᶜ)) {T : Type*}
    [TopologicalSpace T] {τ : T → P.E} (hτ : IsOpenEmbedding τ) (h : ∀ y, P.proj (τ y) ∉ L) :
    IsOpenEmbedding fun y => Φ.symm (τ y) := by
  let e : OpenPartialHomeomorph P.E P'.E :=
    { toFun := Φ.symm
      invFun := Φ
      source := P.proj ⁻¹' Lᶜ
      target := P'.proj ⁻¹' Lᶜ
      map_source' := fun q hq => by rwa [mem_preimage, ← h1, Φ.apply_symm_apply]
      map_target' := fun q hq => by rwa [mem_preimage, h1]
      left_inv' := fun q _ => Φ.apply_symm_apply q
      right_inv' := fun q _ => Φ.symm_apply_apply q
      open_source := hL.isOpen_compl.preimage P.continuous_proj
      open_target := hL.isOpen_compl.preimage P'.continuous_proj
      continuousOn_toFun := h3
      continuousOn_invFun := h2 }
  refine .of_continuous_injective_isOpenMap (h3.comp_continuous hτ.continuous h)
    (Φ.symm.injective.comp hτ.injective) fun O hO => ?_
  rw [← image_image Φ.symm]
  exact e.isOpen_image_of_subset_source (hτ.isOpenMap O hO) (image_subset_iff.2 fun y _ => h y)

/-- **Gluing anew along a closed subset.**  Let `t` be a continuous section of `P` over an open
neighbourhood `V` of the closed subset `L`, and `v` a map of `V` into the group, continuous off `L`.
There is a principal bundle that is `P` off `L` and in which `t v` is a continuous section over
`V`. -/
theorem exists_reglue (P : PrincipalBundle.{w} G B) {L V : Set B} (hL : IsClosed L) (hV : IsOpen V)
    (hLV : L ⊆ V) {t : B → P.E} (ht : ContinuousOn t V) (hp : ∀ b ∈ V, P.proj (t b) = b)
    {v : B → G} (hv : ContinuousOn v (V \ L)) :
    ∃ (P' : PrincipalBundle.{max u v} G B) (Φ : P'.E ≃ P.E), (∀ q, P.proj (Φ q) = P'.proj q) ∧
      (∀ (g : G) q, Φ (op g • q) = op g • Φ q) ∧ ContinuousOn Φ (P'.proj ⁻¹' Lᶜ) ∧
      ContinuousOn Φ.symm (P.proj ⁻¹' Lᶜ) ∧ ContinuousOn (fun b => Φ.symm (op (v b) • t b)) V := by
  choose e he heq using P.exists_trivialization
  let U : Option B → Set B := fun i => i.elim V fun a => (e a).baseSet \ L
  let s : Option B → B → P.E := fun i =>
    i.elim (fun b => op (v b) • t b) fun a b => (e a).toOpenPartialHomeomorph.symm (b, 1)
  have hs : ∀ i, ∀ b ∈ U i, P.proj (s i b) = b := by
    rintro (_ | a) b hb
    · exact (P.proj_smul _ _).trans (hp b hb)
    · exact (e a).proj_symm_apply' hb.1
  have hc : ∀ i, ContinuousOn (s i) (U i \ L) := by
    rintro (_ | a)
    · exact (continuous_op.comp_continuousOn hv).smul (ht.mono sdiff_subset)
    · exact (e a).toOpenPartialHomeomorph.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun b hb =>
          (e a).mem_target.2 hb.1.1
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | a)
    exacts [hV, (e a).open_baseSet.sdiff hL]
  have hcov : ∀ b, ∃ i, b ∈ U i := fun b => by
    by_cases hb : b ∈ L
    exacts [⟨none, hLV hb⟩, ⟨some b, he b, hb⟩]
  have hd : ∀ i j, ∃ d : B → G, ContinuousOn d (U i ∩ U j) ∧
      ∀ b ∈ U i ∩ U j, op (d b) • s j b = s i b := by
    intro i j
    by_cases hij : i = none ∧ j = none
    · obtain ⟨rfl, rfl⟩ := hij
      exact ⟨1, continuousOn_const, fun b _ => by rw [Pi.one_apply, op_one, one_smul]⟩
    · have h4 : U i ∩ U j ⊆ Lᶜ := by
        obtain _ | a := i
        · obtain _ | a := j
          exacts [(hij ⟨rfl, rfl⟩).elim, fun b hb => hb.2.2]
        · exact fun b hb => hb.1.2
      exact P.exists_continuousOn_smul_eq ((hc j).mono fun b hb => ⟨hb.2, h4 hb⟩)
        ((hc i).mono fun b hb => ⟨hb.1, h4 hb⟩) fun b hb => (hs j b hb.2).trans (hs i b hb.1).symm
  obtain ⟨P', Φ, h1, h2, h3⟩ := P.exists_of_sections hU hcov hs hd
  have h4 : ∀ (g : G) q, Φ.symm (op g • q) = op g • Φ.symm q := fun g q =>
    Φ.symm_apply_eq.2 (by rw [h2, Φ.apply_symm_apply])
  have h5 : ∀ q, P'.proj (Φ.symm q) = P.proj q := fun q => by rw [← h1, Φ.apply_symm_apply]
  have h6 : ∀ b, ContinuousOn (s (some b)) (U (some b)) := fun b =>
    (hc (some b)).mono fun _ hb => ⟨hb, And.right hb⟩
  refine ⟨P', Φ, h1, h2, fun q hq => ?_, fun q hq => ?_, h3 none⟩
  · have hb : P'.proj q ∈ U (some (P'.proj q)) := ⟨he _, hq⟩
    refine ((continuousOn_of_section h2 (h3 (some (P'.proj q))) (fun b hb => (h5 _).trans
      (hs _ b hb)) ?_).continuousAt (P'.continuous_proj.continuousAt.preimage_mem_nhds
        ((hU _).mem_nhds hb))).continuousWithinAt
    simpa only [Φ.apply_symm_apply] using h6 _
  · have hb : P.proj q ∈ U (some (P.proj q)) := ⟨he _, hq⟩
    exact ((continuousOn_of_section h4 (h6 _) (hs _) (h3 (some (P.proj q)))).continuousAt
      (P.continuous_proj.continuousAt.preimage_mem_nhds ((hU _).mem_nhds hb))).continuousWithinAt

end PrincipalBundle
