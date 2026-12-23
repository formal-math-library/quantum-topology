/-
Closed subsets with a neighbourhood which retracts onto them, keeping the outside outside.
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.Homotopy.Basic

/-!
# Outward retractions

A closed subset `K` of a space with a collar on its outer side has an open neighbourhood which
deforms onto `K`, fixing `K` and keeping the closure of the complement inside itself.  Such
neighbourhoods compose along closed embeddings, so pieces with corners cut out in several steps
have them too.

## Main definitions

* `BordismPresentation.Signature.HasOutwardRetraction K`: such a neighbourhood exists.

## Main results

* `BordismPresentation.Signature.exists_deformation_of_collar`: the deformation along a collar,
  combined with a deformation of the base of the collar.
* `BordismPresentation.Signature.hasOutwardRetraction_of_collar`,
  `BordismPresentation.Signature.HasOutwardRetraction.image`: one collar, and composition.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Signature

variable {X : Type*} [TopologicalSpace X] {B : Type*} [TopologicalSpace B]
  {S : Type*} [TopologicalSpace S]

/-- Some open neighbourhood `N` of `K` deforms onto `K` by maps `r (t, ·)` of `N` into itself
which fix `K` and keep the closure of the complement of `K` inside itself, the last map being
unchanged when preceded by any of them. -/
def HasOutwardRetraction (K : Set X) : Prop :=
  ∃ N : Set X, IsOpen N ∧ K ⊆ N ∧ ∃ r : C(I × N, N),
    (∀ x, r (0, x) = x) ∧ (∀ x, (r (1, x) : X) ∈ K) ∧
    (∀ (t : I) (x : N), (x : X) ∈ K → r (t, x) = x) ∧
    (∀ (t : I) (x : N), (x : X) ∈ closure Kᶜ → (r (t, x) : X) ∈ closure Kᶜ) ∧
    ∀ (t : I) (x : N), r (1, r (t, x)) = r (1, x)

/-- A deformation along a collar of the outer side of `K`, combined with a deformation of a
neighbourhood `N` of the base `L` of the collar. -/
theorem exists_deformation_of_collar {K : Set X} (hK : IsClosed K) {i : B → X}
    (hi : IsClosedEmbedding i) (hcov : K ∪ range i = univ) {c : EuclideanHalfSpace 1 × S → B}
    (hc : IsOpenEmbedding c) {L N : Set S}
    (hmem : ∀ b, i b ∈ K ↔ ∃ y ∈ L, b = c (Manifold.halfLineMk 0, y)) (hN : IsOpen N)
    (hL : L ⊆ N) (r : C(I × N, N)) (hfix : ∀ (t : I) (y : N), (y : S) ∈ L → r (t, y) = y) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ A : Set X, A = K ∪ (i ∘ c) '' {p | Manifold.halfLineCoord p.1 < ε ∧ p.2 ∈ N} →
      IsOpen A ∧ ∃ h : C(I × A, A), (∀ (t : I) (z : A), (z : X) ∈ K → h (t, z) = z) ∧
        ∀ (t : I) (s : EuclideanHalfSpace 1) (y : N) (z : A),
          Manifold.halfLineCoord s < ε → (z : X) = i (c (s, (y : S))) →
          (h (t, z) : X) =
            i (c (Manifold.halfLineMk ((1 - t) * Manifold.halfLineCoord s), (r (t, y) : S))) := by
  intro A hA
  set D : Set (EuclideanHalfSpace 1 × S) := {p | Manifold.halfLineCoord p.1 < ε ∧ p.2 ∈ N}
    with hDdef
  have hDo : IsOpen D := (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
    continuous_const).inter (hN.preimage continuous_snd)
  have hLD : ∀ y ∈ L, (Manifold.halfLineMk 0, y) ∈ D := fun y hy =>
    ⟨by rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; exact hε, hL hy⟩
  have hmemA : ∀ b, i b ∈ A ↔ b ∈ c '' D := by
    intro b
    rw [hA]
    constructor
    · rintro (h | ⟨p, hp, hpb⟩)
      · obtain ⟨y, hy, rfl⟩ := (hmem b).1 h
        exact ⟨_, hLD y hy, rfl⟩
      · exact ⟨p, hp, hi.injective hpb⟩
    · rintro ⟨p, hp, rfl⟩
      exact Or.inr ⟨p, hp, rfl⟩
  have hKA : K ⊆ A := hA ▸ subset_union_left
  have hAo : IsOpen A := by
    have h : Aᶜ = i '' (c '' D)ᶜ := by
      ext z
      constructor
      · intro hz
        rcases hcov.ge (mem_univ z) with h | ⟨b, rfl⟩
        · exact absurd (hKA h) hz
        · exact ⟨b, fun hb => hz ((hmemA b).2 hb), rfl⟩
      · rintro ⟨b, hb, rfl⟩ hz
        exact hb ((hmemA b).1 hz)
    rw [← isClosed_compl_iff, h]
    exact hi.isClosedMap _ (hc.isOpenMap _ hDo).isClosed_compl
  let κ : K → A := Set.inclusion hKA
  let ψ : D → A := fun p => ⟨i (c (p : EuclideanHalfSpace 1 × S)), (hmemA _).2 ⟨p, p.2, rfl⟩⟩
  have hκ : IsClosedEmbedding κ := by
    refine ⟨IsEmbedding.inclusion hKA, ?_⟩
    have hr : range κ = (Subtype.val : A → X) ⁻¹' K := range_inclusion hKA
    rw [hr]
    exact hK.preimage continuous_subtype_val
  have hψ : IsClosedEmbedding ψ := by
    refine ⟨((hi.isEmbedding.comp hc.isEmbedding).comp IsEmbedding.subtypeVal).codRestrict A _,
      ?_⟩
    have h : range ψ = (Subtype.val : A → X) ⁻¹' range i := by
      ext z
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨b, hb⟩
        obtain ⟨p, hp, hpb⟩ := (hmemA b).1 (hb ▸ z.2)
        exact ⟨⟨p, hp⟩, Subtype.ext ((congrArg i hpb).trans hb)⟩
    rw [h]
    exact hi.isClosed_range.preimage continuous_subtype_val
  let q : C((I × K) ⊕ (I × D), I × A) :=
    ⟨Sum.elim (Prod.map id κ) (Prod.map id ψ), (continuous_id.prodMap hκ.continuous).sumElim
      (continuous_id.prodMap hψ.continuous)⟩
  have hq : IsQuotientMap q := by
    refine ((IsClosedEmbedding.id.prodMap hκ).isClosedMap.sumElim
      (IsClosedEmbedding.id.prodMap hψ).isClosedMap).isQuotientMap q.continuous ?_
    rintro ⟨t, z, hz⟩
    by_cases hzK : z ∈ K
    · exact ⟨Sum.inl (t, ⟨z, hzK⟩), rfl⟩
    · obtain ⟨b, rfl⟩ := (hcov.ge (mem_univ z)).resolve_left hzK
      obtain ⟨p, hp, rfl⟩ := (hmemA b).1 hz
      exact ⟨Sum.inr (t, ⟨p, hp⟩), rfl⟩
  let μ : I × D → D := fun w =>
    ⟨(Manifold.halfLineMk ((1 - w.1) * Manifold.halfLineCoord w.2.1.1),
      (r (w.1, ⟨w.2.1.2, w.2.2.2⟩) : S)), by
      refine ⟨?_, (r _).2⟩
      rw [Manifold.halfLineCoord_mk]
      refine max_lt ((mul_le_of_le_one_left (Manifold.halfLineCoord_nonneg _) ?_).trans_lt
        w.2.2.1) hε
      linarith [w.1.2.1]⟩
  have hμ : Continuous μ := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact Manifold.continuous_halfLineMk.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul (Manifold.continuous_halfLineCoord.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
    · exact continuous_subtype_val.comp (r.continuous.comp (continuous_fst.prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
  let G : C((I × K) ⊕ (I × D), A) :=
    ⟨Sum.elim (fun w => κ w.2) fun w => ψ (μ w), (hκ.continuous.comp continuous_snd).sumElim
      (hψ.continuous.comp hμ)⟩
  have hmixed : ∀ (t : I) (k : K) (p : D), κ k = ψ p → κ k = ψ (μ (t, p)) := by
    intro t k p h
    have h' : (k : X) = i (c (p : EuclideanHalfSpace 1 × S)) := congrArg Subtype.val h
    obtain ⟨y, hy, hyb⟩ := (hmem _).1 (h' ▸ k.2)
    have hp : (p : EuclideanHalfSpace 1 × S) = (Manifold.halfLineMk 0, y) := hc.injective hyb
    rw [h]
    refine congrArg ψ (Subtype.ext ?_)
    have hyN : (p : EuclideanHalfSpace 1 × S).2 ∈ L := by rw [hp]; exact hy
    show (p : EuclideanHalfSpace 1 × S) = _
    refine Prod.ext ?_ (congrArg Subtype.val (hfix t ⟨_, p.2.2⟩ hyN)).symm
    show (p : EuclideanHalfSpace 1 × S).1 = Manifold.halfLineMk _
    rw [hp, Manifold.halfLineCoord_mk_of_nonneg le_rfl, mul_zero]
  have hG : Function.FactorsThrough G q := by
    rintro (⟨t, k⟩ | ⟨t, p⟩) (⟨t', k'⟩ | ⟨t', p'⟩) h <;>
      obtain ⟨ht, hz⟩ := Prod.ext_iff.1 h
    · exact hz
    · change t = t' at ht
      exact ht ▸ hmixed t k p' hz
    · change t = t' at ht
      exact ht ▸ (hmixed t k' p hz.symm).symm
    · change t = t' at ht
      change ψ p = ψ p' at hz
      obtain rfl := hψ.injective hz
      subst ht
      rfl
  have key : ∀ w, hq.lift G hG (q w) = G w := fun w =>
    ContinuousMap.congr_fun (hq.lift_comp G hG) w
  refine ⟨hAo, hq.lift G hG, fun t z hz => ?_, fun t s y z hs hz => ?_⟩
  · exact key (Sum.inl (t, ⟨z, hz⟩))
  · have e : z = ψ ⟨(s, (y : S)), hs, y.2⟩ := Subtype.ext hz
    subst e
    exact congrArg Subtype.val (key (Sum.inr (t, ⟨(s, (y : S)), hs, y.2⟩)))

/-- Where a collar covers the outer side, the closure of the complement is the outer side. -/
theorem closure_compl_eq_range {K : Set X} {i : B → X} (hi : IsClosedEmbedding i)
    (hcov : K ∪ range i = univ) {c : EuclideanHalfSpace 1 × S → B} (hc : Continuous c)
    (hinj : Injective c) (hmem : ∀ b, i b ∈ K ↔ ∃ y, b = c (Manifold.halfLineMk 0, y)) :
    closure Kᶜ = range i := by
  refine (closure_minimal (fun z hz => (hcov.ge (mem_univ z)).resolve_left hz)
    hi.isClosed_range).antisymm ?_
  rintro _ ⟨b, rfl⟩
  by_cases hb : i b ∈ K
  · obtain ⟨y, rfl⟩ := (hmem b).1 hb
    have hcont : ContinuousAt (fun u : ℝ => i (c (Manifold.halfLineMk u, y))) 0 :=
      (hi.continuous.comp (hc.comp (Manifold.continuous_halfLineMk.prodMk
        continuous_const))).continuousAt
    refine mem_closure_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds :
      Filter.Tendsto _ (𝓝[Ioi 0] (0 : ℝ)) _) (eventually_nhdsWithin_of_forall fun u hu hK' => ?_)
    obtain ⟨y', hy'⟩ := (hmem _).1 hK'
    have h1 := congrArg (fun p => Manifold.halfLineCoord p.1) (hinj hy')
    simp only [Manifold.halfLineCoord_mk, max_eq_left (le_of_lt (show (0 : ℝ) < u from hu)),
      max_self] at h1
    exact (ne_of_gt (show (0 : ℝ) < u from hu)) h1
  · exact subset_closure hb

/-- A closed set with a collar on its outer side has an outward retraction. -/
theorem hasOutwardRetraction_of_collar {K : Set X} (hK : IsClosed K) {i : B → X}
    (hi : IsClosedEmbedding i) (hcov : K ∪ range i = univ) {c : EuclideanHalfSpace 1 × S → B}
    (hc : IsOpenEmbedding c) (hmem : ∀ b, i b ∈ K ↔ ∃ y, b = c (Manifold.halfLineMk 0, y)) :
    HasOutwardRetraction K := by
  obtain ⟨hAo, h, hfix, hval⟩ := exists_deformation_of_collar hK hi hcov hc
    (L := univ) (N := univ) (fun b => by simp [hmem b]) isOpen_univ (subset_univ _)
    ⟨fun p => p.2, continuous_snd⟩ (fun _ _ _ => rfl) one_pos _ rfl
  have hcl := closure_compl_eq_range hi hcov hc.continuous hc.injective hmem
  refine ⟨_, hAo, subset_union_left, h, fun z => ?_, fun z => ?_, hfix, fun t z hz => ?_,
    fun t z => ?_⟩
  all_goals by_cases hzK : (z : X) ∈ K
  · exact hfix _ z hzK
  · obtain ⟨⟨s, y⟩, ⟨hs, -⟩, hp⟩ := z.2.resolve_left hzK
    refine Subtype.ext ((hval 0 s ⟨y, mem_univ y⟩ z hs hp.symm).trans ?_)
    rw [← hp]
    simp
  · exact (hfix _ z hzK).symm ▸ hzK
  · obtain ⟨⟨s, y⟩, ⟨hs, -⟩, hp⟩ := z.2.resolve_left hzK
    rw [hval 1 s ⟨y, mem_univ y⟩ z hs hp.symm, hmem]
    exact ⟨y, by simp⟩
  · exact (hfix t z hzK).symm ▸ hz
  · obtain ⟨⟨s, y⟩, ⟨hs, -⟩, hp⟩ := z.2.resolve_left hzK
    rw [hcl, hval t s ⟨y, mem_univ y⟩ z hs hp.symm]
    exact mem_range_self _
  · rw [hfix t z hzK]
  · obtain ⟨⟨s, y⟩, ⟨hs, -⟩, hp⟩ := z.2.resolve_left hzK
    have hs' : Manifold.halfLineCoord
        (Manifold.halfLineMk ((1 - t) * Manifold.halfLineCoord s)) < 1 := by
      rw [Manifold.halfLineCoord_mk]
      refine max_lt ((mul_le_of_le_one_left (Manifold.halfLineCoord_nonneg _) ?_).trans_lt hs)
        one_pos
      linarith [t.2.1]
    refine Subtype.ext ?_
    rw [hval 1 _ ⟨y, mem_univ y⟩ _ hs' (hval t s ⟨y, mem_univ y⟩ z hs hp.symm),
      hval 1 s ⟨y, mem_univ y⟩ z hs hp.symm]
    simp

/-- The closure of the complement of a subset of a closed piece. -/
theorem closure_compl_image {A : Type*} [TopologicalSpace A] {i : A → X}
    (hi : IsClosedEmbedding i) (K : Set A) :
    closure (i '' K)ᶜ = closure (range i)ᶜ ∪ i '' closure Kᶜ := by
  rw [show (i '' K)ᶜ = (range i)ᶜ ∪ i '' Kᶜ from ?_, closure_union, hi.closure_image_eq]
  ext z
  constructor
  · intro hz
    by_cases h : z ∈ range i
    · obtain ⟨a, rfl⟩ := h
      exact Or.inr ⟨a, fun ha => hz ⟨a, ha, rfl⟩, rfl⟩
    · exact Or.inl h
  · rintro (h | ⟨a, ha, rfl⟩) ⟨b, hb, hba⟩
    · exact h ⟨b, hba⟩
    · exact ha (hi.injective hba ▸ hb)

/-- Outward retractions compose along closed embeddings. -/
theorem HasOutwardRetraction.image {A : Type*} [TopologicalSpace A] {i : A → X}
    (hi : IsClosedEmbedding i) (hX : HasOutwardRetraction (range i)) {K : Set A}
    (hK : HasOutwardRetraction K) : HasOutwardRetraction (i '' K) := by
  obtain ⟨N₁, hN₁, hiN, r₁, h₁0, h₁1, h₁fix, h₁cl, h₁st⟩ := hX
  obtain ⟨N₂, hN₂, hKN, r₂, h₂0, h₂1, h₂fix, h₂cl, h₂st⟩ := hK
  let e : A ≃ₜ range i := hi.isEmbedding.toHomeomorph
  let ρ : N₁ → A := fun x => e.symm ⟨(r₁ (1, x) : X), h₁1 x⟩
  have hρi : ∀ x : N₁, i (ρ x) = r₁ (1, x) := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, h₁1 x⟩)
  have hρ : Continuous ρ := e.symm.continuous.comp
    ((continuous_subtype_val.comp (r₁.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _)
  have hρst : ∀ t x, ρ (r₁ (t, x)) = ρ x := fun t x => hi.injective (by
    rw [hρi, hρi, h₁st])
  have hρA : ∀ a : A, ρ ⟨i a, hiN (mem_range_self a)⟩ = a := fun a => hi.injective (by
    rw [hρi, h₁fix 1 ⟨i a, _⟩ (mem_range_self a)])
  set N : Set X := Subtype.val '' (ρ ⁻¹' N₂) with hNdef
  have hNN : ∀ x : N, (x : X) ∈ N₁ := fun x => by obtain ⟨y, -, hy⟩ := x.2; exact hy ▸ y.2
  have hmemN : ∀ (x : N₁), ρ x ∈ N₂ → (x : X) ∈ N := fun x hx => ⟨x, hx, rfl⟩
  let ι : N → N₁ := fun x => ⟨x, hNN x⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hρN : ∀ x : N, ρ (ι x) ∈ N₂ := fun x => by
    obtain ⟨y, hy, hyx⟩ := x.2
    have h : y = ι x := Subtype.ext hyx
    exact h ▸ hy
  have hiN₂ : ∀ a : A, a ∈ N₂ → i a ∈ N := fun a ha =>
    hmemN ⟨i a, hiN (mem_range_self a)⟩ (by rw [hρA]; exact ha)
  let f₁ : C(N, N) := ⟨fun x => ⟨i (ρ (ι x)), hiN₂ _ (hρN x)⟩,
    (hi.continuous.comp (hρ.comp hι)).subtype_mk _⟩
  let f₂ : C(N, N) := ⟨fun x => ⟨i (r₂ (1, ⟨ρ (ι x), hρN x⟩) : A), hiN₂ _ (r₂ _).2⟩,
    (hi.continuous.comp (continuous_subtype_val.comp (r₂.continuous.comp
      (continuous_const.prodMk ((hρ.comp hι).subtype_mk _))))).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id N) f₁ :=
    { toFun := fun p => ⟨r₁ (p.1, ι p.2), hmemN _ (by rw [hρst]; exact hρN p.2)⟩
      continuous_toFun := (continuous_subtype_val.comp (r₁.continuous.comp
        (continuous_fst.prodMk (hι.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun x => Subtype.ext
        (show (r₁ (0, ι x) : X) = x by rw [h₁0])
      map_one_left := fun x => Subtype.ext (hρi (ι x)).symm }
  let H₂ : ContinuousMap.Homotopy f₁ f₂ :=
    { toFun := fun p => ⟨i (r₂ (p.1, ⟨ρ (ι p.2), hρN p.2⟩) : A), hiN₂ _ (r₂ _).2⟩
      continuous_toFun := (hi.continuous.comp (continuous_subtype_val.comp (r₂.continuous.comp
        (continuous_fst.prodMk (((hρ.comp hι).comp continuous_snd).subtype_mk _))))).subtype_mk _
      map_zero_left := fun x => Subtype.ext
        (congrArg (fun a : N₂ => i (a : A)) (h₂0 ⟨ρ (ι x), hρN x⟩))
      map_one_left := fun x => rfl }
  have hstages : ∀ t x, (∃ s, (H₁.trans H₂) (t, x) = H₁ (s, x)) ∨
      ∃ s, (H₁.trans H₂) (t, x) = H₂ (s, x) := by
    intro t x
    rw [ContinuousMap.Homotopy.trans_apply]
    dsimp only
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  have hlast : ∀ x, (H₁.trans H₂) (1, x) = f₂ x := (H₁.trans H₂).apply_one
  refine ⟨N, hN₁.isOpenEmbedding_subtypeVal.isOpenMap _ (hN₂.preimage hρ), ?_,
    (H₁.trans H₂).toContinuousMap, (H₁.trans H₂).apply_zero, fun x => ?_, fun t x hx => ?_,
    fun t x hx => ?_, fun t x => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hiN₂ a (hKN ha)
  · exact (hlast x).symm ▸ ⟨_, h₂1 ⟨ρ (ι x), hρN x⟩, rfl⟩
  · obtain ⟨a, ha, hax⟩ := hx
    have hxι : (ι x : X) ∈ range i := ⟨a, hax⟩
    have ha' : ρ (ι x) = a := hi.injective (by rw [hρi, h₁fix 1 _ hxι]; exact hax.symm)
    rcases hstages t x with ⟨s, h⟩ | ⟨s, h⟩ <;> refine h.trans (Subtype.ext ?_)
    · show (r₁ (s, ι x) : X) = x
      rw [h₁fix s (ι x) hxι]
    · show i (r₂ (s, ⟨ρ (ι x), hρN x⟩) : A) = x
      rw [h₂fix s _ (by show ρ (ι x) ∈ K; rw [ha']; exact ha)]
      exact (congrArg i ha').trans hax
  · rw [closure_compl_image hi] at hx ⊢
    rcases hstages t x with ⟨s, h⟩ | ⟨s, h⟩ <;> show ((H₁.trans H₂) (t, x) : X) ∈ _ <;> rw [h]
    · rcases hx with hx | ⟨a, ha, hax⟩
      · exact Or.inl (h₁cl s (ι x) hx)
      · show (r₁ (s, ι x) : X) ∈ _
        rw [h₁fix s (ι x) ⟨a, hax⟩]
        exact Or.inr ⟨a, ha, hax⟩
    · show i (r₂ (s, ⟨ρ (ι x), hρN x⟩) : A) ∈ _
      by_cases hc : ρ (ι x) ∈ closure Kᶜ
      · exact Or.inr ⟨_, h₂cl s ⟨_, hρN x⟩ hc, rfl⟩
      · have hρK : ρ (ι x) ∈ K := not_not.1 fun h' => hc (subset_closure h')
        rw [h₂fix s _ hρK]
        rcases hx with hx | ⟨a, ha, hax⟩
        · show i (ρ (ι x)) ∈ _
          rw [hρi]
          exact Or.inl (h₁cl 1 (ι x) hx)
        · refine absurd ?_ hc
          have : ρ (ι x) = a := hi.injective (by
            rw [hρi, h₁fix 1 (ι x) ⟨a, hax⟩]; exact hax.symm)
          rwa [this]
  · show (H₁.trans H₂) (1, (H₁.trans H₂) (t, x)) = (H₁.trans H₂) (1, x)
    rw [hlast, hlast]
    refine Subtype.ext (congrArg i ?_)
    rcases hstages t x with ⟨s, h⟩ | ⟨s, h⟩ <;> rw [h]
    · have h' : ρ (ι (H₁ (s, x))) = ρ (ι x) := hρst s (ι x)
      exact congrArg (fun a => (r₂ (1, a) : A)) (Subtype.ext h')
    · have h' : ρ (ι (H₂ (s, x))) = r₂ (s, ⟨ρ (ι x), hρN x⟩) := hρA _
      exact (congrArg (fun a => (r₂ (1, a) : A)) (Subtype.ext h')).trans
        (congrArg Subtype.val (h₂st s _))

end BordismPresentation.Signature
