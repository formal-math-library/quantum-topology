/-
Absorbing a collar along a part of the boundary without rim.
-/
import Canon.BlobComplex.CollaredGluing
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# Absorbing a collar

If `Y` has no boundary, a collar of `Y` in `M` pushes `M` into itself, leaving the rest of `∂M`
fixed and freeing a band for an external collar `Y × [0, 1]`.  So a collared gluing along such a
`Y` is homeomorphic to the plain gluing, compatibly with the two rests.

## Main results

* `FieldTheoryResults.BlobGluing.exists_collarEmbedding`: a collar of a part without rim.
* `FieldTheoryResults.BlobGluing.exists_collarPush`: the push along such a collar.
* `FieldTheoryResults.BlobGluing.exists_homeo_absorbCollar`: the collar is absorbed.
-/

open Set Topology BlobComplex
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y : Manifold k}

/-- A part without rim and its rest do not meet. -/
theorem incl_notMem_range_restIncl (p : BoundaryPart M Y) (hY : Y.rim = ∅) (y : Y) :
    p.incl y ∉ range p.restIncl := fun h => by
  simpa [hY] using (p.incl_mem_range_restIncl_iff y).1 h

/-- A part without rim is open in the boundary. -/
theorem isOpen_range_incl (p : BoundaryPart M Y) (hY : Y.rim = ∅) : IsOpen (range p.incl) := by
  have h : range p.incl = (range p.restIncl)ᶜ := by
    ext x
    refine ⟨?_, fun hx => (p.mem_range_or x).resolve_right hx⟩
    rintro ⟨y, rfl⟩
    exact incl_notMem_range_restIncl p hY y
  rw [h]
  exact (isCompact_range p.restIncl.continuous).isClosed.isOpen_compl

/-- A part without rim has a collar in the manifold, open below its top, meeting the boundary
only in its bottom. -/
theorem exists_collarEmbedding (p : BoundaryPart M Y) (hY : Y.rim = ∅) :
    ∃ κ : C(Y × I, M), IsClosedEmbedding κ ∧ (∀ y, κ (y, 0) = (p.incl y).1) ∧
      (∀ y u, κ (y, u) ∈ M.boundarySet → u = 0) ∧
      IsOpen (κ '' {q | (q.2 : ℝ) < 1}) := by
  obtain ⟨κ, hκ, hκ0, hκb, hκo⟩ := TopManifold.exists_boundaryCollar M.isTopologicalManifold
  let j : C(Y × I, TopManifold.boundary (k + 1) M × I) :=
    ⟨fun q => (p.incl q.1, q.2),
      (p.incl.continuous.comp continuous_fst).prodMk continuous_snd⟩
  have hj : Function.Injective j := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 h
    exact Prod.ext (p.incl_injective h₁) h₂
  refine ⟨κ.comp j, (κ.comp j).continuous.isClosedEmbedding (hκ.injective.comp hj),
    fun y => hκ0 (p.incl y), fun y u h => hκb (p.incl y) u h, ?_⟩
  have himg : (κ.comp j) '' {q | (q.2 : ℝ) < 1} =
      κ '' ((range p.incl ×ˢ univ) ∩ {q | (q.2 : ℝ) < 1}) := by
    ext x
    constructor
    · rintro ⟨⟨y, u⟩, hu, rfl⟩
      exact ⟨(p.incl y, u), ⟨⟨⟨y, rfl⟩, trivial⟩, hu⟩, rfl⟩
    · rintro ⟨⟨b, u⟩, ⟨⟨⟨y, rfl⟩, -⟩, hu⟩, rfl⟩
      exact ⟨(y, u), hu, rfl⟩
  obtain ⟨V, hV, hVe⟩ := hκ.isInducing.isOpen_iff.1 ((isOpen_range_incl p hY).prod isOpen_univ)
  have hcut : κ '' ((range p.incl ×ˢ univ) ∩ {q | (q.2 : ℝ) < 1}) =
      V ∩ κ '' {q | (q.2 : ℝ) < 1} := by
    rw [← hVe, image_preimage_inter]
  rw [himg, hcut]
  exact hV.inter hκo

/-- The affine map of the unit interval onto its upper half. -/
def upperHalf : C(I, I) :=
  ⟨fun u => ⟨(1 + u) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩, by fun_prop⟩

/-- The affine map of the unit interval onto its lower half, reversing the direction. -/
def lowerHalfReversed : C(I, I) :=
  ⟨fun t => ⟨(1 - t) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩, by fun_prop⟩

/-- The push of `M` along a collar: an injection moving the collar into its upper half and fixing
every point off the collar. -/
theorem exists_collarPush (κ : C(Y × I, M)) (hκ : IsClosedEmbedding κ)
    (hκo : IsOpen (κ '' {q | (q.2 : ℝ) < 1})) :
    ∃ push : C(M, M), Function.Injective push ∧ (∀ y u, push (κ (y, u)) = κ (y, upperHalf u)) ∧
      (∀ m, m ∉ range κ → push m = m) ∧
      ∀ m, (∃ m₀, push m₀ = m) ∨ ∃ y t, κ (y, lowerHalfReversed t) = m := by
  classical
  let e : Y × I ≃ₜ range κ := hκ.isEmbedding.toHomeomorph
  let f : M → M := fun m => if h : m ∈ range κ then
    κ ((e.symm ⟨m, h⟩).1, upperHalf (e.symm ⟨m, h⟩).2) else m
  have hf : ∀ y u, f (κ (y, u)) = κ (y, upperHalf u) := fun y u => by
    have he : e.symm ⟨κ (y, u), mem_range_self _⟩ = (y, u) :=
      e.injective (Subtype.ext (by rw [e.apply_symm_apply]; rfl))
    simp only [f, dif_pos (mem_range_self _), he]
  have hf' : ∀ m, m ∉ range κ → f m = m := fun m hm => dif_neg hm
  have hhalf : ∀ u : I, (upperHalf u : ℝ) = 1 ↔ (u : ℝ) = 1 := fun u => by
    show (1 + (u : ℝ)) / 2 = 1 ↔ _
    constructor <;> intro h <;> linarith
  have hout : ∀ m, m ∈ (κ '' {q | (q.2 : ℝ) < 1})ᶜ → f m = m := by
    intro m hm
    by_cases h : m ∈ range κ
    · obtain ⟨⟨y, u⟩, rfl⟩ := h
      have hu : (u : ℝ) = 1 := u.2.2.eq_of_not_lt fun hlt => hm ⟨(y, u), hlt, rfl⟩
      rw [hf, Subtype.ext (((hhalf u).2 hu).trans hu.symm)]
    · exact hf' m h
  have hcont : Continuous f := by
    have h₁ : ContinuousOn f (range κ) := continuousOn_iff_continuous_domRestrict.2 (by
      have : (range κ).domRestrict f =
          fun z => κ ((e.symm z).1, upperHalf (e.symm z).2) := by
        funext z
        exact dif_pos z.2
      rw [this]
      fun_prop)
    have h₂ : ContinuousOn f (κ '' {q | (q.2 : ℝ) < 1})ᶜ := continuousOn_id.congr hout
    rw [← continuousOn_univ]
    refine (h₁.union_of_isClosed h₂ hκ.isClosed_range hκo.isClosed_compl).mono fun m _ => ?_
    by_cases h : m ∈ range κ
    exacts [Or.inl h, Or.inr fun h' => h (image_subset_range _ _ h')]
  refine ⟨⟨f, hcont⟩, fun a b h => ?_, hf, hf', fun m => ?_⟩
  · replace h : f a = f b := h
    by_cases ha : a ∈ range κ <;> by_cases hb : b ∈ range κ
    · obtain ⟨⟨y, u⟩, rfl⟩ := ha
      obtain ⟨⟨z, v⟩, rfl⟩ := hb
      rw [hf, hf] at h
      obtain ⟨rfl, h'⟩ := Prod.mk_inj.1 (hκ.injective h)
      have h'' : (1 + (u : ℝ)) / 2 = (1 + (v : ℝ)) / 2 := congrArg Subtype.val h'
      rw [show u = v from Subtype.ext (by linarith)]
    · obtain ⟨⟨y, u⟩, rfl⟩ := ha
      rw [hf, hf' b hb] at h
      exact absurd ⟨_, h⟩ hb
    · obtain ⟨⟨z, v⟩, rfl⟩ := hb
      rw [hf, hf' a ha] at h
      exact absurd ⟨_, h.symm⟩ ha
    · rwa [hf' a ha, hf' b hb] at h
  · by_cases h : m ∈ range κ
    · obtain ⟨⟨y, u⟩, rfl⟩ := h
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · refine Or.inr ⟨y, ⟨1 - 2 * u, by linarith, by linarith [u.2.1]⟩, ?_⟩
        refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
        show (1 - (1 - 2 * (u : ℝ))) / 2 = u
        ring
      · refine Or.inl ⟨κ (y, ⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩), (hf _ _).trans ?_⟩
        refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
        show (1 + (2 * (u : ℝ) - 1)) / 2 = u
        ring
    · exact Or.inl ⟨m, hf' m h⟩

variable {p : BoundaryPart M Y} {p' : BoundaryPart M' Y}

/-- Points of the two sides have the same image in the glued manifold exactly if they are equal
or a pair of copies of one point of `Y`. -/
theorem gluing_proj_eq_iff (W : p.GluedAlong p') (x x' : M.sum M') :
    W.gluing.proj x = W.gluing.proj x' ↔ x = x' ∨ ∃ y,
      (x = Sum.inl (p.incl y).1 ∧ x' = Sum.inr (p'.incl y).1) ∨
        (x = Sum.inr (p'.incl y).1 ∧ x' = Sum.inl (p.incl y).1) := by
  rw [W.gluing.proj_eq_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
    rw [W.fst_eq, W.snd_eq] at hq
    exact ⟨y, hq⟩
  · rintro ⟨y, hy⟩
    exact ⟨W.seamEquiv y, by rwa [W.fst_eq, W.snd_eq]⟩

/-- Along a part without rim the collar of a collared gluing is absorbed: the collared gluing is
homeomorphic to the plain one by a map that keeps both rests. -/
theorem exists_homeo_absorbCollar (hY : Y.rim = ∅) (W : p.GluedAlong p')
    (X : CollaredGluing p p') :
    ∃ e : X.total ≃ₜ W.total,
      (∀ a, e (X.left (p.restIncl a).1) = W.gluing.proj (Sum.inl (p.restIncl a).1)) ∧
        ∀ a, e (X.right (p'.restIncl a).1) = W.gluing.proj (Sum.inr (p'.restIncl a).1) := by
  obtain ⟨κ, hκ, hκ0, hκb, hκo⟩ := exists_collarEmbedding p hY
  obtain ⟨push, hpush, hpushκ, hpusho, hpushs⟩ := exists_collarPush κ hκ hκo
  let π : C((M.sum (Y.cylinder zero_lt_one)).sum M', X.total) :=
    ⟨Sum.elim (Sum.elim X.left X.collar) X.right, continuous_sumElim.2
      ⟨continuous_sumElim.2 ⟨X.left.continuous, X.collar.continuous⟩, X.right.continuous⟩⟩
  let Φ : C(Y.cylinder (zero_lt_one' ℝ), M) :=
    ⟨fun q => κ (q.1, lowerHalfReversed q.2), κ.continuous.comp
      (continuous_fst.prodMk (lowerHalfReversed.continuous.comp continuous_snd))⟩
  let g : C((M.sum (Y.cylinder zero_lt_one)).sum M', W.total) :=
    W.gluing.proj.comp ⟨Sum.elim (Sum.elim (fun m => Sum.inl (push m)) fun q => Sum.inl (Φ q))
      Sum.inr, continuous_sumElim.2 ⟨continuous_sumElim.2
        ⟨continuous_inl.comp push.continuous, continuous_inl.comp Φ.continuous⟩, continuous_inr⟩⟩
  have hπs : Function.Surjective π := fun x => by
    rcases X.mem_range_or x with ⟨m, rfl⟩ | ⟨q, rfl⟩ | ⟨m, rfl⟩
    exacts [⟨Sum.inl (Sum.inl m), rfl⟩, ⟨Sum.inl (Sum.inr q), rfl⟩, ⟨Sum.inr m, rfl⟩]
  have hΦ : Function.Injective Φ := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 (hκ.injective h)
    have h₃ : (1 - (a.2 : ℝ)) / 2 = (1 - (b.2 : ℝ)) / 2 := congrArg Subtype.val h₂
    exact Prod.ext h₁ (Subtype.ext (by linarith))
  have hpushΦ : ∀ m q, push m = Φ q ↔ (p.incl q.1).1 = m ∧ (q.2 : ℝ) = 0 := by
    intro m q
    constructor
    · intro h
      by_cases hm : m ∈ range κ
      · obtain ⟨⟨y, u⟩, rfl⟩ := hm
        rw [hpushκ] at h
        obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 (hκ.injective h)
        have h₃ : (1 + (u : ℝ)) / 2 = (1 - (q.2 : ℝ)) / 2 := congrArg Subtype.val h₂
        refine ⟨?_, by linarith [u.2.1, q.2.2.1]⟩
        rw [← hκ0, show u = 0 from Subtype.ext (show (u : ℝ) = 0 by linarith [u.2.1, q.2.2.1]),
          h₁]
      · rw [hpusho m hm] at h
        exact absurd ⟨_, h.symm⟩ hm
    · rintro ⟨rfl, hq⟩
      rw [← hκ0, hpushκ]
      refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
      show (1 + (0 : ℝ)) / 2 = (1 - (q.2 : ℝ)) / 2
      rw [hq]
      ring
  have hpushY : ∀ m y, push m ≠ (p.incl y).1 := by
    intro m y h
    by_cases hm : m ∈ range κ
    · obtain ⟨⟨z, u⟩, rfl⟩ := hm
      rw [hpushκ] at h
      have h0 := congrArg Subtype.val (hκb z _ (h ▸ (p.incl y).2))
      replace h0 : (1 + (u : ℝ)) / 2 = 0 := h0
      linarith [u.2.1]
    · rw [hpusho m hm] at h
      exact hm ⟨(y, 0), (hκ0 y).trans h.symm⟩
  have hΦY : ∀ q y, Φ q = (p.incl y).1 ↔ q.1 = y ∧ (q.2 : ℝ) = 1 := by
    intro q y
    constructor
    · intro h
      rw [← hκ0] at h
      obtain ⟨h₁, h₂⟩ := Prod.mk_inj.1 (hκ.injective h)
      have h₃ : (1 - (q.2 : ℝ)) / 2 = 0 := congrArg Subtype.val h₂
      exact ⟨h₁, by linarith⟩
    · rintro ⟨rfl, hq⟩
      rw [← hκ0]
      refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
      show (1 - (q.2 : ℝ)) / 2 = 0
      rw [hq]
      norm_num
  have hll : ∀ a b : M, W.gluing.proj (Sum.inl a) = W.gluing.proj (Sum.inl b) ↔ a = b := by
    refine fun a b => ⟨fun h => ?_, fun h => congrArg _ (congrArg Sum.inl h)⟩
    rcases (gluing_proj_eq_iff W _ _).1 h with h | ⟨y, ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [Sum.inl.inj h, absurd h Sum.inl_ne_inr, absurd h Sum.inl_ne_inr]
  have hrr : ∀ a b : M', W.gluing.proj (Sum.inr a) = W.gluing.proj (Sum.inr b) ↔ a = b := by
    refine fun a b => ⟨fun h => ?_, fun h => congrArg _ (congrArg Sum.inr h)⟩
    rcases (gluing_proj_eq_iff W _ _).1 h with h | ⟨y, ⟨h, -⟩ | ⟨-, h⟩⟩
    exacts [Sum.inr.inj h, absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  have hlr : ∀ (a : M) (b : M'), W.gluing.proj (Sum.inl a) = W.gluing.proj (Sum.inr b) ↔
      ∃ y, a = (p.incl y).1 ∧ b = (p'.incl y).1 := by
    refine fun a b => ⟨fun h => ?_, fun ⟨y, ha, hb⟩ => (gluing_proj_eq_iff W _ _).2
      (Or.inr ⟨y, Or.inl ⟨congrArg Sum.inl ha, congrArg Sum.inr hb⟩⟩)⟩
    rcases (gluing_proj_eq_iff W _ _).1 h with h | ⟨y, ⟨ha, hb⟩ | ⟨h, -⟩⟩
    exacts [absurd h Sum.inl_ne_inr, ⟨y, Sum.inl.inj ha, Sum.inr.inj hb⟩, absurd h Sum.inl_ne_inr]
  have hcm : ∀ m q, g (Sum.inl (Sum.inl m)) = g (Sum.inl (Sum.inr q)) ↔
      X.left m = X.collar q := fun m q =>
    ((hll _ _).trans (hpushΦ m q)).trans (X.left_eq_collar_iff m q).symm
  have hmr : ∀ m m', g (Sum.inl (Sum.inl m)) ≠ g (Sum.inr m') := fun m m' h => by
    obtain ⟨y, hy, -⟩ := (hlr _ _).1 h
    exact hpushY m y hy
  have hcr : ∀ q m', g (Sum.inl (Sum.inr q)) = g (Sum.inr m') ↔ X.collar q = X.right m' := by
    intro q m'
    rw [eq_comm (a := X.collar q), X.right_eq_collar_iff]
    refine (hlr _ _).trans ⟨?_, fun ⟨hm, hq⟩ => ⟨q.1, (hΦY q q.1).2 ⟨rfl, hq⟩, hm.symm⟩⟩
    rintro ⟨y, hy, hm⟩
    obtain ⟨h₁, h₂⟩ := (hΦY q y).1 hy
    exact ⟨h₁ ▸ hm.symm, h₂⟩
  have key : ∀ a b, g a = g b ↔ π a = π b := by
    rintro ((a | a) | a) ((b | b) | b)
    · exact (hll _ _).trans ((hpush.eq_iff).trans X.left_injective.eq_iff.symm)
    · exact hcm a b
    · exact iff_of_false (hmr a b) (X.left_ne_right a b)
    · exact (eq_comm.trans (hcm b a)).trans eq_comm
    · exact (hll _ _).trans ((hΦ.eq_iff).trans X.collar_injective.eq_iff.symm)
    · exact hcr a b
    · exact iff_of_false (fun h => hmr b a h.symm) fun h => X.left_ne_right b a h.symm
    · exact (eq_comm.trans (hcr b a)).trans eq_comm
    · exact (hrr _ _).trans X.right_injective.eq_iff.symm
  let F : X.total → W.total := fun x => g (Function.surjInv hπs x)
  have hF : ∀ a, F (π a) = g a := fun a => (key _ _).2 (Function.surjInv_eq hπs _)
  have hFc : Continuous F := by
    rw [(π.continuous.isClosedMap.isQuotientMap π.continuous hπs).continuous_iff]
    exact g.continuous.congr fun a => (hF a).symm
  have hFb : Function.Bijective F := by
    refine ⟨fun x x' h => ?_, fun w => ?_⟩
    · obtain ⟨a, rfl⟩ := hπs x
      obtain ⟨b, rfl⟩ := hπs x'
      rw [hF, hF] at h
      exact (key a b).1 h
    · obtain ⟨m | m, rfl⟩ := W.gluing.proj_surjective w
      · rcases hpushs m with ⟨m₀, rfl⟩ | ⟨y, t, rfl⟩
        · exact ⟨π (Sum.inl (Sum.inl m₀)), hF _⟩
        · exact ⟨π (Sum.inl (Sum.inr (y, t))), hF _⟩
      · exact ⟨π (Sum.inr m), hF _⟩
  refine ⟨Manifold.homeoOfBijective F hFc hFb, fun a => (hF (Sum.inl (Sum.inl _))).trans ?_,
    fun a => hF (Sum.inr _)⟩
  refine (hll _ _).2 (hpusho _ ?_)
  rintro ⟨⟨y, u⟩, h⟩
  have hu := hκb y u (h ▸ (p.restIncl a).2)
  subst hu
  rw [hκ0] at h
  exact incl_notMem_range_restIncl p hY y ⟨a, (Subtype.ext h.symm)⟩

end FieldTheoryResults.BlobGluing

end
