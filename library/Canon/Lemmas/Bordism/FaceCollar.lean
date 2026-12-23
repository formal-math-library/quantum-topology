/-
Collars of a face, as they enter the gluings of bordisms between bordisms.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.SumCollar
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Collars of a face

`BordismB.IsFaceCollar I J c` says that `c : [0, ∞) × F → A` is, near `{0} × F`, a collar of the
face `F` of `A`.

## Main results

* `BordismB.isFaceCollar_of_compactSpace`: an injective local diffeomorphism of the whole of
  `[0, ∞) × F`, with `F` compact and `A` Hausdorff, is such a collar; so are the collars of the
  bordisms and of the bordisms between bordisms.
* `BordismB.IsFaceCollar.of_comp_eq`: only the germ along `{0} × F` matters, and a diffeomorphism
  of `A` carries collars to collars.
* `BordismB.IsFaceCollar.comp_prodMap`: the face may be reparametrised by a diffeomorphism.
* `BordismB.isFaceCollar_inCollar`, `BordismB.TwoBordism.isFaceCollar_targetCollar` and the like:
  the collars of bordisms and of bordisms between bordisms.
* `BordismB.isFaceCollar_sumCollar_iff`: a collar of a disjoint union of faces is a pair of
  collars.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F']
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {A' : Type} [TopologicalSpace A'] [ChartedSpace H A']
  {c : EuclideanHalfSpace 1 × F → A}

/-- The inclusion of a face is continuous. -/
theorem IsFaceCollar.continuous_face (h : IsFaceCollar I J c) :
    Continuous fun y : F => c (halfLineMk 0, y) :=
  h.1.continuous

/-- The inclusion of a face is injective. -/
theorem IsFaceCollar.injective_face (h : IsFaceCollar I J c) :
    Injective fun y : F => c (halfLineMk 0, y) :=
  h.1.injective

/-- A collar of a face is a local diffeomorphism at every point of the face. -/
theorem IsFaceCollar.isLocalDiffeomorphAt (h : IsFaceCollar I J c) (y : F) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ c (halfLineMk 0, y) := by
  obtain ⟨U, -, hU, -, hl⟩ := h.2
  exact hl ⟨_, hU y⟩

/-- A collar of a face carries an open neighbourhood of the face injectively onto an open
neighbourhood of the image of the face, by a local diffeomorphism. -/
theorem IsFaceCollar.exists_injOn_isOpen_image (h : IsFaceCollar I J c) :
    ∃ U : Set (EuclideanHalfSpace 1 × F), IsOpen U ∧ IsOpen (c '' U) ∧
      (∀ y : F, (halfLineMk 0, y) ∈ U) ∧ InjOn c U ∧
      IsLocalDiffeomorphOn ((𝓡∂ 1).prod J) I ∞ c U := by
  obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
  refine ⟨U, hUo, isOpen_iff_mem_nhds.2 ?_, hU, hi, hl⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨Φ, hpΦ, heq⟩ := hl ⟨p, hp⟩
  refine Filter.mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hUo) inter_subset_left).mem_nhds
      ⟨p, ⟨hpΦ, hp⟩, (heq hpΦ).symm⟩) ?_
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨q, hq.2, heq hq.1⟩

/-- An injective local diffeomorphism of the whole half-cylinder with closed face is a collar of
that face. -/
theorem isFaceCollar_of_isLocalDiffeomorph
    (h : Topology.IsClosedEmbedding fun y : F => c (halfLineMk 0, y))
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c) : IsFaceCollar I J c :=
  ⟨h, univ, isOpen_univ, fun _ => trivial, hi.injOn, fun p => hc p⟩

/-- An injective local diffeomorphism of the whole half-cylinder over a compact manifold, into a
Hausdorff manifold, is a collar of a face. -/
theorem isFaceCollar_of_compactSpace [CompactSpace F] [T2Space A]
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hi : Injective c) : IsFaceCollar I J c :=
  isFaceCollar_of_isLocalDiffeomorph ((hc.isLocalHomeomorph.continuous.comp
      (continuous_const.prodMk continuous_id)).isClosedEmbedding
    fun _ _ hy => congrArg Prod.snd (hi hy)) hc hi

/-- Over an empty face every map is a collar. -/
theorem isFaceCollar_of_isEmpty [IsEmpty F] (c : EuclideanHalfSpace 1 × F → A) :
    IsFaceCollar I J c :=
  ⟨.of_continuous_injective_isClosedMap (continuous_of_const fun y => isEmptyElim y)
    (fun y => isEmptyElim y) (fun s _ => by
      rw [eq_empty_of_isEmpty s, image_empty]
      exact isClosed_empty), univ, isOpen_univ, fun _ => trivial, fun p => isEmptyElim p.2,
    fun p => isEmptyElim p.1.2⟩

/-- A map which, after a diffeomorphism of the pieces, agrees near the face with a collar is
itself a collar. -/
theorem IsFaceCollar.of_comp_eq (h : IsFaceCollar I J c) (φ : A' ≃ₘ^∞⟮I, I⟯ A)
    {c' : EuclideanHalfSpace 1 × F → A'} {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p : EuclideanHalfSpace 1 × F, p.1.1 0 < ε → φ (c' p) = c p) :
    IsFaceCollar I J c' := by
  have h0 : ∀ y : F, ((halfLineMk 0, y) : EuclideanHalfSpace 1 × F).1.1 0 < ε := fun y => by
    show halfLineCoord (halfLineMk 0) < ε
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact hε
  obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
  have hopen : IsOpen {p : EuclideanHalfSpace 1 × F | halfLineCoord p.1 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  refine ⟨?_, U ∩ {p | halfLineCoord p.1 < ε}, hUo.inter hopen, fun y => ⟨hU y, h0 y⟩,
    fun p hp q hq hpq => hi hp.1 hq.1 (by rw [← hc p hp.2, ← hc q hq.2, hpq]), fun q => ?_⟩
  · have he : (fun y : F => c' (halfLineMk 0, y)) =
        φ.symm ∘ fun y : F => c (halfLineMk 0, y) := funext fun y => by
      rw [Function.comp_apply, ← hc _ (h0 y), φ.symm_apply_apply]
    rw [he]
    exact φ.symm.toHomeomorph.isClosedEmbedding.comp h.1
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hl ⟨q.1, q.2.1⟩).comp I A' (φ.symm.isLocalDiffeomorph _)) ?_
    filter_upwards [hopen.mem_nhds q.2.2] with p hp
    rw [Function.comp_apply, ← hc p hp, φ.symm_apply_apply]

/-- A collar of a face stays one when the face is reparametrised by a diffeomorphism. -/
theorem IsFaceCollar.comp_prodMap (h : IsFaceCollar I J c) (e : F' ≃ₘ^∞⟮J, J⟯ F) :
    IsFaceCollar I J (c ∘ Prod.map id e) :=
  ⟨h.1.comp e.toHomeomorph.isClosedEmbedding, by
    obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
    exact ⟨Prod.map id e ⁻¹' U, hUo.preimage (continuous_id.prodMap e.continuous),
      fun y => hU (e y), fun p hp q hq hpq => injective_id.prodMap e.injective (hi hp hq hpq),
      fun p => IsLocalDiffeomorphAt.comp I A
        (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph _)
        (hl ⟨_, p.2⟩)⟩⟩

/-- A collar of a disjoint union of faces in a disjoint union, made of two maps, is a pair of
collars. -/
theorem isFaceCollar_sumCollar_iff {c' : EuclideanHalfSpace 1 × F' → A'} :
    IsFaceCollar I J (sumCollar c c') ↔ IsFaceCollar I J c ∧ IsFaceCollar I J c' := by
  have he : (fun y : F ⊕ F' => sumCollar c c' (halfLineMk 0, y)) =
      Sum.map (fun y : F => c (halfLineMk 0, y)) (fun y : F' => c' (halfLineMk 0, y)) :=
    funext fun y => by rcases y with y | y <;> rfl
  constructor
  · rintro ⟨hf, U, hUo, hU, hi, hl⟩
    rw [he] at hf
    have hl₀ : Topology.IsClosedEmbedding fun y : F => c (halfLineMk 0, y) :=
      Topology.IsClosedEmbedding.inl.of_comp_iff.1 (hf.comp .inl)
    have hr₀ : Topology.IsClosedEmbedding fun y : F' => c' (halfLineMk 0, y) :=
      Topology.IsClosedEmbedding.inr.of_comp_iff.1 (hf.comp .inr)
    refine ⟨⟨hl₀, Prod.map id Sum.inl ⁻¹' U, hUo.preimage (continuous_id.prodMap continuous_inl),
        fun y => hU (Sum.inl y), fun p hp q hq hpq =>
          (injective_id.prodMap Sum.inl_injective) (hi hp hq (congrArg Sum.inl hpq)), fun p => ?_⟩,
      ⟨hr₀, Prod.map id Sum.inr ⁻¹' U, hUo.preimage (continuous_id.prodMap continuous_inr),
        fun y => hU (Sum.inr y), fun p hp q hq hpq =>
          (injective_id.prodMap Sum.inr_injective) (hi hp hq (congrArg Sum.inr hpq)), fun p => ?_⟩⟩
    · obtain ⟨⟨t, y⟩, hp⟩ := p
      have h1 := hl ⟨(t, Sum.inl y), hp⟩
      have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
          (Prod.map id Sum.inl : EuclideanHalfSpace 1 × F → EuclideanHalfSpace 1 × (F ⊕ F'))
          (t, y) :=
        (isLocalDiffeomorphAt_inl _).comp _ _
          ((Diffeomorph.prodSumDistrib J (𝓡∂ 1) F F' (EuclideanHalfSpace 1) ∞).symm
            |>.isLocalDiffeomorph _)
      exact isLocalDiffeomorphAt_inl_comp_iff.1 (hj.comp I _ h1)
    · obtain ⟨⟨t, y⟩, hp⟩ := p
      have h1 := hl ⟨(t, Sum.inr y), hp⟩
      have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
          (Prod.map id Sum.inr : EuclideanHalfSpace 1 × F' → EuclideanHalfSpace 1 × (F ⊕ F'))
          (t, y) :=
        (isLocalDiffeomorphAt_inr _).comp _ _
          ((Diffeomorph.prodSumDistrib J (𝓡∂ 1) F F' (EuclideanHalfSpace 1) ∞).symm
            |>.isLocalDiffeomorph _)
      exact isLocalDiffeomorphAt_inr_comp_iff.1 (hj.comp I _ h1)
  · rintro ⟨⟨hf, U, hUo, hU, hi, hl⟩, ⟨hf', U', hUo', hU', hi', hl'⟩⟩
    refine ⟨?_, ⇑(Homeomorph.prodSumDistrib (X := EuclideanHalfSpace 1) (Y := F) (Z := F')) ⁻¹'
        {a | Sum.elim (· ∈ U) (· ∈ U') a},
      (isOpen_sum_iff (s := {a | Sum.elim (· ∈ U) (· ∈ U') a})).2 ⟨hUo, hUo'⟩ |>.preimage
        (Homeomorph.continuous _), ?_, ?_, ?_⟩
    · rw [he]
      refine .of_continuous_injective_isClosedMap (hf.continuous.sumMap hf'.continuous)
        (hf.injective.sumMap hf'.injective) fun s hs => ?_
      have hs' := isClosed_sum_iff.1 hs
      rw [isClosed_sum_iff]
      constructor
      · convert hf.isClosedMap _ hs'.1 using 1
        ext a; constructor
        · rintro ⟨y | y, hy, h⟩
          · exact ⟨y, hy, Sum.inl_injective h⟩
          · exact absurd h Sum.inr_ne_inl
        · rintro ⟨y, hy, rfl⟩; exact ⟨Sum.inl y, hy, rfl⟩
      · convert hf'.isClosedMap _ hs'.2 using 1
        ext a; constructor
        · rintro ⟨y | y, hy, h⟩
          · exact absurd h Sum.inl_ne_inr
          · exact ⟨y, hy, Sum.inr_injective h⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨Sum.inr y, hy, rfl⟩
    · rintro (y | y)
      exacts [hU y, hU' y]
    · rintro ⟨t, y | y⟩ hp ⟨t', z | z⟩ hq h
      · cases hi hp hq (Sum.inl_injective h); rfl
      · exact (Sum.inl_ne_inr h).elim
      · exact (Sum.inr_ne_inl h).elim
      · cases hi' hp hq (Sum.inr_injective h); rfl
    · rintro ⟨⟨t, y | y⟩, hp⟩
      · exact isLocalDiffeomorphAt_sumCollar_inl (hl ⟨_, hp⟩)
      · exact isLocalDiffeomorphAt_sumCollar_inr (hl' ⟨_, hp⟩)

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The collar of the incoming end of a bordism is a collar of that face. -/
theorem isFaceCollar_inCollar (W : BordismB M N) :
    IsFaceCollar (𝓡∂ (m + 1)) (𝓡 m) W.inCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_inCollar W.injective_inCollar

/-- The collar of the outgoing end of a bordism is a collar of that face. -/
theorem isFaceCollar_outCollar (W : BordismB M N) :
    IsFaceCollar (𝓡∂ (m + 1)) (𝓡 m) W.outCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_outCollar W.injective_outCollar

namespace TwoBordism

variable {S T : BordismB M N} (W : TwoBordism S T)

/-- The collar of the source of a bordism between bordisms is a collar of that face. -/
theorem isFaceCollar_sourceCollar :
    IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) W.sourceCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_sourceCollar W.injective_sourceCollar

/-- The collar of the target of a bordism between bordisms is a collar of that face. -/
theorem isFaceCollar_targetCollar :
    IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) W.targetCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_targetCollar W.injective_targetCollar

/-- The collar of the side over the first manifold is a collar of that face. -/
theorem isFaceCollar_inCollar :
    IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) W.inCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_inCollar W.injective_inCollar

/-- The collar of the side over the second manifold is a collar of that face. -/
theorem isFaceCollar_outCollar :
    IsFaceCollar ((𝓡∂ 1).prod (𝓡∂ (m + 1))) (𝓡∂ (m + 1)) W.outCollar :=
  isFaceCollar_of_compactSpace W.isLocalDiffeomorph_outCollar W.injective_outCollar

end TwoBordism

end BordismB
