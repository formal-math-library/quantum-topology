import Canon.Lemmas.Bordism.HalationGermOpen
import Canon.Lemmas.Manifold.EmbeddingImage

/-!
# Gluings of haloed bordisms are pushouts

A gluing of two haloed bordisms `V : A → B` and `V' : B → C` is covered by the two pieces, and near
`B` its smooth structure is determined by the halations: the two maps of the lower halations are
open embeddings that agree with each other along `B`. So a map out of the gluing is smooth when it
is covered by maps of the halations of the two pieces which agree along `B`.

## Main results

* `HaloedBordism.IsHaloGluing.existsUnique_contMDiff`: a gluing is a pushout;
* `HaloedBordism.IsHaloGluing.existsUnique_diffeomorph`: two gluings have exactly one diffeomorphism
  that is compatible with the two pieces.
-/

open Set Topology Manifold Module TopologicalSpace SmoothManifoldCat Filter
open scoped ContDiff

namespace SmoothManifoldCat.CoorientedHalation.Germ

variable {X Y Y' : SmoothManifoldCat} {k : ℕ} {h : X.CoorientedHalation k} {f : X.M → Y.M}
  {f' : X.M → Y'.M}

/-- A germ is a smooth embedding of an open subset of the halation. -/
theorem isSmoothEmbedding_toEmb (ψ : h.Germ Y f) :
    IsSmoothEmbedding h.Y.I Y.I ∞ (ψ.toEmb.toFun : ψ.nbhd.1 → Y.M) :=
  ψ.toEmb.isSmoothEmbedding

/-- A germ into a manifold of the dimension of the halation has an open image. -/
theorem isOpen_range (ψ : h.Germ Y f) (hY : finrank ℝ Y.E = k) :
    IsOpen (range ψ.toEmb.toFun) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, rfl⟩
  exact range_mem_nhds_of_isImmersion (I := h.Y.I) (M := ψ.nbhd.1) (J := Y.I)
    ψ.isSmoothEmbedding_toEmb.isImmersion (h.dim_eq.trans hY.symm)
    ((ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val (I := h.Y.I) (u := ψ.nbhd.1)).2
      (ψ.nbhd.2.2 p.2))

/-- Two germs on the same halation differ by a smooth map near each point, if the first one goes to
a manifold of the dimension of the halation. -/
theorem exists_contMDiffAt_comp_eq (ψ : h.Germ Y f) (ψ' : h.Germ Y' f') (hY : finrank ℝ Y.E = k)
    (x : X.M) :
    ∃ χ : Y.M → Y'.M, ContMDiffAt Y.I Y'.I ∞ χ (f x) ∧
      ∀ᶠ z in 𝓝 (h.emb.toFun x), ∀ (h₁ : z ∈ ψ.nbhd.1) (h₂ : z ∈ ψ'.nbhd.1),
        χ (ψ.toEmb.toFun ⟨z, h₁⟩) = ψ'.toEmb.toFun ⟨z, h₂⟩ := by
  classical
  have hx : h.emb.toFun x ∈ ψ.nbhd.1 := ψ.nbhd.2.1 ⟨x, rfl⟩
  have hx' : h.emb.toFun x ∈ ψ'.nbhd.1 := ψ'.nbhd.2.1 ⟨x, rfl⟩
  have hψ : IsLocalDiffeomorphAt h.Y.I Y.I ∞ (ψ.toEmb.toFun : ψ.nbhd.1 → Y.M) ⟨_, hx⟩ :=
    ψ.isSmoothEmbedding_toEmb.isLocalDiffeomorph_of_isOpen_range (ψ.isOpen_range hY) _
  let G : h.Y.M → Y'.M := fun z =>
    if hz : z ∈ ψ'.nbhd.1 then ψ'.toEmb.toFun ⟨z, hz⟩ else f' x
  have hG : ContMDiffAt h.Y.I Y'.I ∞ G (h.emb.toFun x) :=
    (contMDiffAt_subtype_iff (U := ψ'.nbhd.1) (x := ⟨_, hx'⟩)).1
      ((ψ'.isSmoothEmbedding_toEmb.contMDiff ⟨_, hx'⟩).congr_of_eventuallyEq
        (.of_forall fun z => dif_pos z.2))
  have hinv := hψ.localInverse_left_inv hψ.localInverse_mem_target
  refine ⟨fun z => G (hψ.localInverse z).1, ?_, ?_⟩
  · rw [← ψ.apply_emb x]
    have h1 : ContMDiffAt Y.I h.Y.I ∞ (fun z => ((hψ.localInverse z : ψ.nbhd.1) : h.Y.M))
        (ψ.toEmb.toFun ⟨_, hx⟩) :=
      (contMDiff_subtype_val (I := h.Y.I) (U := ψ.nbhd.1)).contMDiffAt.comp _
        hψ.localInverse_contMDiffAt
    refine ContMDiffAt.comp (g := G) _ ?_ h1
    rwa [hinv]
  · rw [← ψ.nbhd.1.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨_, hx⟩, eventually_map]
    filter_upwards [hψ.localInverse_eventuallyEq_left] with z hz h₁ h₂
    have hz' : hψ.localInverse (ψ.toEmb.toFun z) = z := hz
    simp only [Subtype.coe_eta, hz', G, dif_pos h₂]

/-- A property holds near a point of the embedded manifold when it holds near it in the halation,
for a germ into a manifold of the dimension of the halation. -/
theorem eventually_iff (ψ : h.Germ Y f) (hY : finrank ℝ Y.E = k) (x : X.M) {Q : Y.M → Prop} :
    (∀ᶠ y in 𝓝 (f x), Q y) ↔
      ∀ᶠ z in 𝓝 (h.emb.toFun x), ∀ hz : z ∈ ψ.nbhd.1, Q (ψ.toEmb.toFun ⟨z, hz⟩) := by
  have hx : h.emb.toFun x ∈ ψ.nbhd.1 := ψ.nbhd.2.1 ⟨x, rfl⟩
  have hψ : IsOpenEmbedding (ψ.toEmb.toFun : ψ.nbhd.1 → Y.M) :=
    ⟨ψ.isSmoothEmbedding_toEmb.isEmbedding, ψ.isOpen_range hY⟩
  rw [← ψ.apply_emb x, ← hψ.map_nhds_eq, eventually_map,
    ← ψ.nbhd.1.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨_, hx⟩, eventually_map]
  exact ⟨fun H => H.mono fun z hz _ => hz, fun H => H.mono fun z hz => hz z.2⟩

/-- If `χ` carries the germ `ψ` over `e ∘ q` to the germ `ψ'` over `e' ∘ φ ∘ q`, then it carries
`e` to `e' ∘ φ` near the points of the image of `q`. -/
theorem eventually_apply_eq {Z Z' : SmoothManifoldCat} {e : Z.M → Y.M} {e' : Z'.M → Y'.M}
    {q : X.M → Z.M} {φ : Z.M → Z'.M} {χ : Y.M → Y'.M} (ψ : h.Germ Y (e ∘ q))
    (ψ' : h.Germ Y' (e' ∘ φ ∘ q)) (hq : IsInducing q) {x : X.M}
    (hχ : ∀ᶠ z in 𝓝 (h.emb.toFun x), ∀ (h₁ : z ∈ ψ.nbhd.1) (h₂ : z ∈ ψ'.nbhd.1),
      χ (ψ.toEmb.toFun ⟨z, h₁⟩) = ψ'.toEmb.toFun ⟨z, h₂⟩) :
    ∀ᶠ y in 𝓝[range q] (q x), χ (e y) = e' (φ y) := by
  rw [← hq.map_nhds_eq, eventually_map]
  filter_upwards [h.emb.isSmoothEmbedding.isEmbedding.continuous.continuousAt.eventually hχ]
    with y hy
  have := hy (ψ.nbhd.2.1 ⟨y, rfl⟩) (ψ'.nbhd.2.1 ⟨y, rfl⟩)
  rwa [ψ.apply_emb, ψ'.apply_emb] at this

end SmoothManifoldCat.CoorientedHalation.Germ

namespace HaloedBordism

variable {n : ℕ} {A B C : HaloedObject n} {V : HaloedBordism A B} {V' : HaloedBordism B C}

/-- A map of halations that carries the germ of `H₁` to that of `L₁` at a point of `B` carries the
germ of `H₂` to that of `L₂` there, if `H₁` and `H₂` as well as `L₁` and `L₂` agree along `B`. -/
theorem eventually_apply_eq_of_commutes {Z Z' : SmoothManifoldCat} {hZ : Z.HaloPair n}
    {hZ' : Z'.HaloPair n} {k₁ : V.W.M → Z.M} {k₂ : V'.W.M → Z.M} {l₁ : V.W.M → Z'.M}
    {l₂ : V'.W.M → Z'.M} {H₁ : V.halo.Hom hZ k₁} {H₂ : V'.halo.Hom hZ k₂}
    {L₁ : V.halo.Hom hZ' l₁} {L₂ : V'.halo.Hom hZ' l₂} (hH : V.idOut.Commutes H₁ V'.idIn H₂)
    (hL : V.idOut.Commutes L₁ V'.idIn L₂) {χ : hZ.low.Y.M → hZ'.low.Y.M} {b : B.X.M}
    (hχ : ∀ᶠ z in 𝓝 (V.halo.low.emb.toFun (V.inclOut b)),
      ∀ (h₁ : z ∈ H₁.low.nbhd.1) (h₂ : z ∈ L₁.low.nbhd.1),
        χ (H₁.low.toEmb.toFun ⟨z, h₁⟩) = L₁.low.toEmb.toFun ⟨z, h₂⟩) :
    ∀ᶠ z in 𝓝 (V'.halo.low.emb.toFun (V'.inclIn b)),
      ∀ (h₁ : z ∈ H₂.low.nbhd.1) (h₂ : z ∈ L₂.low.nbhd.1),
        χ (H₂.low.toEmb.toFun ⟨z, h₁⟩) = L₂.low.toEmb.toFun ⟨z, h₂⟩ := by
  obtain ⟨O, hO, hH⟩ := hH.2.1
  obtain ⟨O', hO', hL⟩ := hL.2.1
  have hχ' := hχ.and ((H₁.low.nbhd.1.isOpen.eventually_mem
    (H₁.low.nbhd.2.1 ⟨V.inclOut b, rfl⟩)).and
      (L₁.low.nbhd.1.isOpen.eventually_mem (L₁.low.nbhd.2.1 ⟨V.inclOut b, rfl⟩)))
  refine (V'.idIn.low.eventually_iff V'.halo.low.dim_eq b).2 ?_
  filter_upwards [(V.idOut.low.eventually_iff V.halo.low.dim_eq b).1 hχ',
    V.idOut.low.nbhd.1.isOpen.mem_nhds (V.idOut.low.nbhd.2.1 ⟨b, rfl⟩),
    mem_nhdsSet_iff_forall.1 hO _ ⟨b, rfl⟩, mem_nhdsSet_iff_forall.1 hO' _ ⟨b, rfl⟩]
    with z hz hzV hzO hzO' hzI h₁ h₂
  obtain ⟨hz, hz₁, hz₂⟩ := hz hzV
  have := hz hz₁ hz₂
  rw [hH z hzO hzV hz₁ hzI trivial h₁, hL z hzO' hzV hz₂ hzI trivial h₂] at this
  exact this

variable {V'' : HaloedBordism A C} {k₁ : V.W.M → V''.W.M} {k₂ : V'.W.M → V''.W.M}
  {H₁ : V.halo.Hom V''.halo k₁} {H₂ : V'.halo.Hom V''.halo k₂}

namespace IsHaloGluing

/-- A map out of a gluing is smooth if its restrictions to the two pieces are covered by maps of
halations that agree along `B`. -/
theorem contMDiff (h : V.IsHaloGluing V' V'' H₁ H₂) {Z : SmoothManifoldCat} {hZ : Z.HaloPair n}
    {φ : V''.W.M → Z.M} {L₁ : V.halo.Hom hZ (φ ∘ k₁)} {L₂ : V'.halo.Hom hZ (φ ∘ k₂)}
    (hL : V.idOut.Commutes L₁ V'.idIn L₂) : ContMDiff V''.W.I Z.I ∞ φ := by
  obtain ⟨hk₁, hk₂, hu, hi, -, -, hH, -⟩ := h
  have key : ContMDiff V''.W.I hZ.low.Y.I ∞ (hZ.low.emb.toFun ∘ φ) := by
    intro y
    obtain ⟨χ, hχ, h₁, h₂⟩ : ∃ χ : V''.halo.low.Y.M → hZ.low.Y.M,
        ContMDiffAt V''.halo.low.Y.I hZ.low.Y.I ∞ χ (V''.halo.low.emb.toFun y) ∧
        (∀ᶠ z in 𝓝[range k₁] y, χ (V''.halo.low.emb.toFun z) = hZ.low.emb.toFun (φ z)) ∧
        ∀ᶠ z in 𝓝[range k₂] y, χ (V''.halo.low.emb.toFun z) = hZ.low.emb.toFun (φ z) := by
      by_cases hy₁ : y ∈ range k₁
      · obtain ⟨x, rfl⟩ := hy₁
        obtain ⟨χ, hχ, hx⟩ :=
          H₁.low.exists_contMDiffAt_comp_eq L₁.low V''.halo.low.dim_eq x
        refine ⟨χ, hχ, H₁.low.eventually_apply_eq L₁.low hk₁.2.1.isInducing hx, ?_⟩
        by_cases hy₂ : k₁ x ∈ range k₂
        · obtain ⟨b, hb⟩ := hi.subset ⟨⟨x, rfl⟩, hy₂⟩
          obtain rfl : V.inclOut b = x := hk₁.2.1.injective hb
          have hb' : k₁ (V.inclOut b) = k₂ (V'.inclIn b) := congrFun hH.1 b
          rw [hb']
          exact H₂.low.eventually_apply_eq L₂.low hk₂.2.1.isInducing
            (eventually_apply_eq_of_commutes hH hL hx)
        · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
            (hk₂.2.1.isClosed_range.isOpen_compl.mem_nhds hy₂)] with z hz hz' using absurd hz hz'
      · obtain ⟨x, rfl⟩ := (hu.symm.subset (mem_univ y)).resolve_left hy₁
        obtain ⟨χ, hχ, hx⟩ := H₂.low.exists_contMDiffAt_comp_eq L₂.low V''.halo.low.dim_eq x
        refine ⟨χ, hχ, ?_, H₂.low.eventually_apply_eq L₂.low hk₂.2.1.isInducing hx⟩
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (hk₁.2.1.isClosed_range.isOpen_compl.mem_nhds hy₁)] with z hz hz' using absurd hz hz'
    refine (hχ.comp y (V''.halo.low.emb.isSmoothEmbedding.contMDiff y)).congr_of_eventuallyEq ?_
    rw [← nhdsWithin_univ, ← hu, nhdsWithin_union]
    exact (eventually_sup.2 ⟨h₁, h₂⟩).mono fun z hz => hz.symm
  exact (ContMDiff.iff_comp_isImmersion hZ.low.emb.isSmoothEmbedding.isImmersion).2
    ⟨hZ.low.emb.isSmoothEmbedding.isEmbedding.continuous_iff.2 key.continuous, key⟩

/-- Two maps out of a gluing are equal if they are equal on the two pieces. -/
theorem hom_ext (h : V.IsHaloGluing V' V'' H₁ H₂) {Z : Type*} {φ ψ : V''.W.M → Z}
    (h₁ : φ ∘ k₁ = ψ ∘ k₁) (h₂ : φ ∘ k₂ = ψ ∘ k₂) : φ = ψ := by
  funext y
  obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := h.2.2.1.symm.subset (mem_univ y)
  exacts [congrFun h₁ x, congrFun h₂ x]

/-- **A gluing is a pushout.** Maps of the two pieces that are covered by maps of halations which
agree along `B` come from exactly one smooth map of the gluing. -/
theorem existsUnique_contMDiff (h : V.IsHaloGluing V' V'' H₁ H₂) {Z : SmoothManifoldCat}
    {hZ : Z.HaloPair n} {l₁ : V.W.M → Z.M} {l₂ : V'.W.M → Z.M} {L₁ : V.halo.Hom hZ l₁}
    {L₂ : V'.halo.Hom hZ l₂} (hL : V.idOut.Commutes L₁ V'.idIn L₂) :
    ∃! φ : V''.W.M → Z.M, ContMDiff V''.W.I Z.I ∞ φ ∧ φ ∘ k₁ = l₁ ∧ φ ∘ k₂ = l₂ := by
  have hφ (y : V''.W.M) : ∃ z, (∀ x, k₁ x = y → z = l₁ x) ∧ ∀ x, k₂ x = y → z = l₂ x := by
    obtain ⟨hk₁, hk₂, hu, hi, -, -, hH, -⟩ := h
    by_cases hy₁ : y ∈ range k₁
    · obtain ⟨x, rfl⟩ := hy₁
      refine ⟨l₁ x, fun x' hx' => by rw [hk₁.2.1.injective hx'], fun x' hx' => ?_⟩
      obtain ⟨b, hb⟩ := hi.subset ⟨⟨x, rfl⟩, x', hx'⟩
      obtain rfl : V.inclOut b = x := hk₁.2.1.injective hb
      obtain rfl : V'.inclIn b = x' := hk₂.2.1.injective ((congrFun hH.1 b).symm.trans hx'.symm)
      exact congrFun hL.1 b
    · obtain ⟨x, rfl⟩ := (hu.symm.subset (mem_univ y)).resolve_left hy₁
      exact ⟨l₂ x, fun x' hx' => absurd ⟨x', hx'⟩ hy₁,
        fun x' hx' => by rw [hk₂.2.1.injective hx']⟩
  choose φ hφ using hφ
  obtain rfl : φ ∘ k₁ = l₁ := funext fun x => (hφ _).1 x rfl
  obtain rfl : φ ∘ k₂ = l₂ := funext fun x => (hφ _).2 x rfl
  exact ⟨φ, ⟨h.contMDiff hL, rfl, rfl⟩, fun ψ hψ => h.hom_ext hψ.2.1 hψ.2.2⟩

/-- **A gluing is unique.** Two gluings of the same haloed bordisms have exactly one diffeomorphism
that is compatible with the maps of the two pieces. -/
theorem existsUnique_diffeomorph (h : V.IsHaloGluing V' V'' H₁ H₂) {W : HaloedBordism A C}
    {l₁ : V.W.M → W.W.M} {l₂ : V'.W.M → W.W.M} {L₁ : V.halo.Hom W.halo l₁}
    {L₂ : V'.halo.Hom W.halo l₂} (h' : V.IsHaloGluing V' W L₁ L₂) :
    ∃! φ : Diffeomorph V''.W.I W.W.I V''.W.M W.W.M ∞, φ ∘ k₁ = l₁ ∧ φ ∘ k₂ = l₂ := by
  obtain ⟨φ, ⟨hφ, h₁, h₂⟩, -⟩ := h.existsUnique_contMDiff h'.2.2.2.2.2.2.1
  obtain ⟨ψ, ⟨hψ, h₁', h₂'⟩, -⟩ := h'.existsUnique_contMDiff h.2.2.2.2.2.2.1
  have e : ψ ∘ φ = id := h.hom_ext (by rw [Function.comp_assoc, h₁, h₁', Function.id_comp])
    (by rw [Function.comp_assoc, h₂, h₂', Function.id_comp])
  have e' : φ ∘ ψ = id := h'.hom_ext (by rw [Function.comp_assoc, h₁', h₁, Function.id_comp])
    (by rw [Function.comp_assoc, h₂', h₂, Function.id_comp])
  exact ⟨⟨⟨φ, ψ, congrFun e, congrFun e'⟩, hφ, hψ⟩, ⟨h₁, h₂⟩, fun χ hχ =>
    DFunLike.coe_injective (h.hom_ext (hχ.1.trans h₁.symm) (hχ.2.trans h₂.symm))⟩

end IsHaloGluing

end HaloedBordism
