/-
Closed manifolds which are doubles of two fillings, and fillings with the same end.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Bordism.BordismGroup
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The double of two fillings

A closed oriented 4-manifold covered by two fillings of `Y`, the second reversed, which meet in
their ends alone, `t` to `-t`, has the class of their double.  The difference of two fillings
changes sign when they are exchanged, is kept when both ends are renamed by one diffeomorphism
of `Y`, and does not change when a filling is replaced by one isomorphic to it, where the
isomorphism need only agree with a translation of the end far out.

## Main results

* `BordismPresentation.Signature.Filling.delta_eq_mk_of_cover`: recognising the double.
* `BordismPresentation.Signature.Filling.delta_symm`, `delta_map`.
* `BordismPresentation.Signature.Filling.Iso`, `delta_congr_left`, `delta_congr_right`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismPresentation.Signature

open BordismB

/-- Closed oriented manifolds with an orientation preserving diffeomorphism have one class. -/
theorem mk_eq_mk_of_diffeomorph {d : ℕ} {M N : ClosedOrientedManifold d}
    (e : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.carrier) (he : M.orientation.Preserves N.orientation e) :
    BordismGroup.mk M = BordismGroup.mk N :=
  BordismGroup.mk_eq_mk ⟨ofDiffeo e he⟩

/-- An increasing diffeomorphism of the line which is the identity up to `q` and a translation
by `c` from some time on. -/
theorem exists_lineShift (q c : ℝ) :
    ∃ ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      Manifold.lineOrientation.Preserves Manifold.lineOrientation ψ ∧ (∀ t ≤ q, ψ t = t) ∧
      ∃ Q, ∀ t, Q ≤ t → ψ t = t + c := by
  set L := 4 * |c| + 1 with hLdef
  have hL : 0 < L := by positivity
  let f : ℝ → ℝ := fun t => t + c * Real.smoothTransition ((t - q) / L)
  have hf : ContDiff ℝ ∞ f := contDiff_id.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L)))
  have hd : ∀ t, HasDerivAt f (1 + c * (deriv Real.smoothTransition ((t - q) / L) * (1 / L))) t :=
    fun t => (hasDerivAt_id t).add (((((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp)).differentiableAt).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const q).div_const L)).const_mul c)
  have hpos : ∀ t, 0 < 1 + c * (deriv Real.smoothTransition ((t - q) / L) * (1 / L)) := fun t => by
    set D := deriv Real.smoothTransition ((t - q) / L)
    have h2 : D ≤ 2 := Real.deriv_smoothTransition_le_two _
    have h0 : 0 ≤ D := Real.deriv_smoothTransition_nonneg _
    rw [show 1 + c * (D * (1 / L)) = (L + c * D) / L by field_simp]
    refine div_pos ?_ hL
    nlinarith [neg_abs_le c, abs_nonneg c]
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hd hpos
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f := fun t =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hf.contMDiff y)
      (by
        rw [mfderiv_eq_fderiv, (hd t).hasFDerivAt.fderiv]
        have hb : Bijective fun u : ℝ =>
            u * (1 + c * (deriv Real.smoothTransition ((t - q) / L) * (1 / L))) :=
          ⟨fun _ _ h => mul_right_cancel₀ (hpos t).ne' h,
            fun u => ⟨u / _, div_mul_cancel₀ u (hpos t).ne'⟩⟩
        exact hb)
  have hlow : ∀ t ≤ q, f t = t := fun t ht => by
    simp [f, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ht) hL.le)]
  have hhigh : ∀ t, q + L ≤ t → f t = t + c := fun t ht => by
    simp [f, Real.smoothTransition.one_of_one_le
      ((one_le_div hL).2 (show L ≤ t - q by linarith))]
  have hsurj : Surjective f := hf.continuous.surjective
    (tendsto_atTop.2 fun b => (eventually_ge_atTop (max (q + L) (b - c))).mono fun t ht => by
      rw [hhigh t ((le_max_left _ _).trans ht)]; linarith [(le_max_right _ _).trans ht])
    (tendsto_atBot.2 fun b => (eventually_le_atBot (min q b)).mono fun t ht => by
      rw [hlow t (ht.trans (min_le_left _ _))]; exact ht.trans (min_le_right _ _))
  exact ⟨hloc.diffeomorphOfBijective ⟨hmono.injective, hsurj⟩,
    fun t => Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hd t) (hpos t) _,
    hlow, q + L, hhigh⟩

namespace Filling

variable {Y Y' : ClosedOrientedManifold 3} [Nonempty Y.carrier]

omit [Nonempty Y.carrier] in
/-- The flip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flip :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (flip : ℝ × Y.carrier → ℝ × Y.carrier) :=
  (Diffeomorph.mk (Function.Involutive.toPerm flip fun p => by simp [flip]) contMDiff_flip
    contMDiff_flip).isLocalDiffeomorph

/-- **Recognising the double.**  A closed oriented manifold covered by a copy of `A` and a copy
of `B` reversed, which meet in their ends alone, `t` to `-t`, has the class of their double. -/
theorem delta_eq_mk_of_cover (A B : Filling Y) (M : ClosedOrientedManifold 4)
    {f : A.carrier → M.carrier} {g : B.carrier → M.carrier}
    (hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f) (hg : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g)
    (hfo : A.orientation.Preserves M.orientation f)
    (hgo : (-B.orientation).Preserves M.orientation g) (hfi : Injective f) (hgi : Injective g)
    (hend : ∀ t y, f (A.endMap (t, y)) = g (B.endMap (-t, y)))
    (hmeet : ∀ x z, f x = g z → x ∈ range A.endMap) (hcover : range f ∪ range g = univ) :
    A.delta B = BordismGroup.mk M := by
  have hσ : ∀ x ∈ (A.doubleGluing B).U, f x = g ((A.doubleGluing B).σ x) := by
    rintro _ ⟨⟨t, y⟩, rfl⟩
    simpa [doubleGluing] using hend t y
  have hs := A.isSmooth_doubleGluing B
  have hloc := Manifold.OpenGluing.isLocalDiffeomorph_desc hs hσ hf hg
  have hbij : Bijective ((A.doubleGluing B).desc f g) := by
    refine ⟨(A.doubleGluing B).injective_desc hσ hfi hgi fun x z h => ?_, fun m => ?_⟩
    · have hx := hmeet x z h
      exact ⟨hx, hgi ((hσ x hx).symm.trans h)⟩
    · rcases hcover.symm ▸ mem_univ m with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨_, Manifold.OpenGluing.desc_inl _ f g x⟩
      · exact ⟨_, Manifold.OpenGluing.desc_inr _ hσ z⟩
  refine mk_eq_mk_of_diffeomorph (hloc.diffeomorphOfBijective hbij) ?_
  exact Manifold.OpenGluing.preserves_desc
    ⟨fun x hx => (hs.1 x hx).of_le (by simp), fun x hx => (hs.2 x hx).of_le (by simp)⟩
    (A.preserves_inl_double B) (A.preserves_inr_double B) hσ
    (hf.contMDiff.of_le (by simp)) (hg.contMDiff.of_le (by simp)) hfo hgo

/-- The inclusion of the first filling into the double is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inl_double (A B : Filling Y) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (A.doubleGluing B).inl :=
  Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_doubleGluing B)

/-- The inclusion of the second filling into the double is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inr_double (A B : Filling Y) :
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (A.doubleGluing B).inr :=
  Manifold.OpenGluing.isLocalDiffeomorphAt_inr (A.isSmooth_doubleGluing B)

/-- In the double the end of `A` is the end of `B` flipped. -/
theorem inr_endMap (A B : Filling Y) (t : ℝ) (y : Y.carrier) :
    (A.doubleGluing B).inr (B.endMap (-t, y)) = (A.doubleGluing B).inl (A.endMap (t, y)) := by
  rw [← flipMap_endMap A B t y]
  exact (A.doubleGluing B).inr_σ (mem_range_self _)

/-- The two fillings cover their double. -/
theorem range_inl_union_range_inr (A B : Filling Y) :
    range (A.doubleGluing B).inl ∪ range (A.doubleGluing B).inr = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨a | b, rfl⟩ := (A.doubleGluing B).surjective_proj p
  exacts [.inl (mem_range_self a), .inr (mem_range_self b)]

/-- **The difference changes sign when the fillings are exchanged.** -/
theorem delta_symm (A B : Filling Y) : B.delta A = -A.delta B := by
  rw [delta_eq_mk_of_cover B A (A.double B).reverse (A.isLocalDiffeomorph_inr_double B)
    (A.isLocalDiffeomorph_inl_double B) ?_ ?_ (A.doubleGluing B).inr_injective
    (A.doubleGluing B).inl_injective (fun t y => by
      have h := A.inr_endMap B (-t) y
      rw [neg_neg] at h
      exact h)
    (fun x z h => ?_) (by rw [union_comm]; exact A.range_inl_union_range_inr B),
    BordismGroup.mk_reverse]
  · rfl
  · intro x
    exact (Manifold.Orientation.neg_preserves_iff.1 (A.preserves_inr_double B)) x
  · exact Manifold.Orientation.preserves_neg_neg_iff.2 (A.preserves_inl_double B)
  · obtain ⟨⟨⟨t, y⟩, rfl⟩, hz⟩ := (A.doubleGluing B).inl_eq_inr_iff.1 h.symm
    exact ⟨(-t, y), by rw [← hz]; simp [doubleGluing]⟩

/-- The end renamed by a diffeomorphism. -/
def map (A : Filling Y) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e) : Filling Y' where
  carrier := A.carrier
  orientation := A.orientation
  endMap := A.endMap ∘ Prod.map id e.symm
  isLocalDiffeomorph_endMap p :=
    IsLocalDiffeomorphAt.comp (𝓡 4) A.carrier
      (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e.symm).isLocalDiffeomorph p)
      (A.isLocalDiffeomorph_endMap _)
  injective_endMap := A.injective_endMap.comp (injective_id.prodMap e.symm.injective)
  preserves_endMap p :=
    (A.preserves_endMap _).comp
      (Manifold.Orientation.Preserves.prodMap (fun t => Manifold.lineOrientation.preservesAt_id t)
        (Manifold.Orientation.Preserves.diffeomorph_symm he) mdifferentiable_id
        (e.symm.mdifferentiable (by simp)) p)
      ((A.isLocalDiffeomorph_endMap.contMDiff _).mdifferentiableAt (by simp))
      (((contMDiff_id.prodMap e.symm.contMDiff) p).mdifferentiableAt (by simp))
  isClosed_image_ge a := by
    rw [image_comp, show Prod.map id e.symm '' {p : ℝ × Y'.carrier | a ≤ p.1} =
        {p : ℝ × Y.carrier | a ≤ p.1} from Set.ext fun p =>
      ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ hq, fun hp => ⟨(p.1, e p.2), hp, by simp [Prod.map]⟩⟩]
    exact A.isClosed_image_ge a
  isCompact_compl a := by
    rw [image_comp, show Prod.map id e.symm '' {p : ℝ × Y'.carrier | a < p.1} =
        {p : ℝ × Y.carrier | a < p.1} from Set.ext fun p =>
      ⟨fun ⟨q, hq, hqp⟩ => hqp ▸ hq, fun hp => ⟨(p.1, e p.2), hp, by simp [Prod.map]⟩⟩]
    exact A.isCompact_compl a

omit [Nonempty Y.carrier] in
/-- The renamed end. -/
@[simp]
theorem map_endMap (A : Filling Y) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e) (t : ℝ) (y : Y'.carrier) :
    (A.map e he).endMap (t, y) = A.endMap (t, e.symm y) := rfl

/-- **Renaming both ends keeps the difference.** -/
theorem delta_map [Nonempty Y'.carrier] (A B : Filling Y)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier) (he : Y.orientation.Preserves Y'.orientation e) :
    (A.map e he).delta (B.map e he) = A.delta B :=
  delta_eq_mk_of_cover (A.map e he) (B.map e he) (A.double B)
    (A.isLocalDiffeomorph_inl_double B) (A.isLocalDiffeomorph_inr_double B)
    (A.preserves_inl_double B) (A.preserves_inr_double B)
    (A.doubleGluing B).inl_injective (A.doubleGluing B).inr_injective
    (fun t y => (A.inr_endMap B t (e.symm y)).symm)
    (fun x _ h => by
      obtain ⟨⟨⟨t, y⟩, rfl⟩, -⟩ := (A.doubleGluing B).inl_eq_inr_iff.1 h
      exact ⟨(t, e y), congrArg A.endMap (Prod.ext rfl (e.symm_apply_apply y))⟩)
    (A.range_inl_union_range_inr B)

/-- An isomorphism of fillings: a diffeomorphism which preserves orientation and, far out, carries
end to end up to a translation of the line. -/
structure Iso (A B : Filling Y) where
  /-- The diffeomorphism. -/
  toDiffeomorph : A.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ B.carrier
  preserves : A.orientation.Preserves B.orientation toDiffeomorph
  eventually_end : ∃ a c : ℝ, ∀ t y, a < t →
    toDiffeomorph (A.endMap (t, y)) = B.endMap (t + c, y)

/-- The inverse isomorphism. -/
def Iso.symm {A B : Filling Y} (F : Iso A B) : Iso B A where
  toDiffeomorph := F.toDiffeomorph.symm
  preserves := F.preserves.diffeomorph_symm
  eventually_end := by
    obtain ⟨a, c, h⟩ := F.eventually_end
    refine ⟨a + c, -c, fun t y ht => ?_⟩
    rw [← F.toDiffeomorph.symm_apply_apply (A.endMap (t + -c, y)),
      h _ _ (by linarith), neg_add_cancel_right]

/-- A change of the coordinate of the line which is the identity below some time extends over the
filling. -/
theorem exists_endShift (B : Filling Y) (ψ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
    (hψo : Manifold.lineOrientation.Preserves Manifold.lineOrientation ψ) {q : ℝ}
    (hψ : ∀ t ≤ q, ψ t = t) :
    ∃ J : B.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ B.carrier, B.orientation.Preserves B.orientation J ∧
      ∀ t y, J (B.endMap (t, y)) = B.endMap (ψ t, y) := by
  classical
  let J : (ℝ → ℝ) → B.carrier → B.carrier := fun φ =>
    extend B.endMap (fun p => B.endMap (φ p.1, p.2)) id
  have hJ : ∀ φ p, J φ (B.endMap p) = B.endMap (φ p.1, p.2) := fun φ p =>
    B.injective_endMap.extend_apply _ _ p
  have hnear : ∀ φ : ℝ → ℝ, (∀ t ≤ q, φ t = t) → ∀ x ∉ range B.endMap,
      ∀ᶠ z in 𝓝 x, J φ z = z := fun φ hφ x hx => by
    obtain ⟨s, hs, hxs, hst⟩ := B.exists_core_nhd hx q
    filter_upwards [hs.mem_nhds hxs] with z hz
    by_cases hzr : z ∈ range B.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hzr
      rw [hJ, hφ t (hst t y hz).le]
    · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hzr ⟨p, hp⟩
  have hsymm : ∀ t ≤ q, ψ.symm t = t := fun t ht => by
    conv_lhs => rw [← hψ t ht, ψ.symm_apply_apply]
  have hsmooth : ∀ φ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ, (∀ t ≤ q, φ t = t) →
      ContMDiff (𝓡 4) (𝓡 4) ∞ (J φ) := fun φ hφ x => by
    by_cases hx : x ∈ range B.endMap
    · refine ContMDiffAt.congr_of_eventuallyEq (f := fun z => B.endMap (φ (B.coord z).1,
          (B.coord z).2)) ((B.isLocalDiffeomorph_endMap.contMDiff.comp
        (φ.contMDiff.prodMap contMDiff_id)).contMDiffAt.comp x (B.contMDiffAt_coord hx)) ?_
      filter_upwards [B.isOpenEmbedding_endMap.isOpen_range.mem_nhds hx] with z hz
      obtain ⟨p, rfl⟩ := hz
      rw [hJ, coord_endMap]
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear φ hφ x hx)
  have hinv : ∀ φ φ' : ℝ → ℝ, (∀ t, φ' (φ t) = t) → ∀ x, J φ' (J φ x) = x :=
    fun φ φ' h x => by
      by_cases hx : x ∈ range B.endMap
      · obtain ⟨p, rfl⟩ := hx
        rw [hJ, hJ, h]
      · have h' : ∀ χ, J χ x = x := fun χ => extend_apply' _ _ _ fun ⟨p, hp⟩ => hx ⟨p, hp⟩
        rw [h', h']
  refine ⟨⟨⟨J ψ, J ψ.symm, hinv _ _ ψ.symm_apply_apply, hinv _ _ ψ.apply_symm_apply⟩,
    hsmooth ψ hψ, hsmooth ψ.symm hsymm⟩, fun x => ?_, fun t y => hJ _ _⟩
  by_cases hx : x ∈ range B.endMap
  · obtain ⟨p, rfl⟩ := hx
    refine Manifold.Orientation.PreservesAt.of_comp_right (B.preserves_endMap p) ?_
      ((hsmooth ψ hψ _).mdifferentiableAt (by simp))
      ((B.isLocalDiffeomorph_endMap.contMDiff p).mdifferentiableAt (by simp))
    exact ((B.preserves_endMap _).comp
      (Manifold.Orientation.Preserves.prodMap hψo (fun y => Y.orientation.preservesAt_id y)
        (ψ.mdifferentiable (by simp)) mdifferentiable_id p)
      ((B.isLocalDiffeomorph_endMap.contMDiff _).mdifferentiableAt (by simp))
      (((ψ.contMDiff.prodMap contMDiff_id) p).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun q => (hJ _ q).symm)
  · exact (B.orientation.preservesAt_id x).congr_of_eventuallyEq
      ((hnear ψ hψ x hx).mono fun z hz => hz.symm)

/-- An isomorphism may be changed to one which carries end to end exactly, far out. -/
theorem Iso.exists_exact {A B : Filling Y} (F : Iso A B) :
    ∃ G : A.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ B.carrier, A.orientation.Preserves B.orientation G ∧
      ∃ a, ∀ t y, a < t → G (A.endMap (t, y)) = B.endMap (t, y) := by
  obtain ⟨a, c, h⟩ := F.eventually_end
  obtain ⟨ψ, hψo, hψ, Q, hQ⟩ := exists_lineShift 0 (-c)
  obtain ⟨J, hJo, hJ⟩ := B.exists_endShift ψ hψo hψ
  refine ⟨F.toDiffeomorph.trans J, F.preserves.diffeomorph_trans hJo, max a (Q - c),
    fun t y ht => ?_⟩
  rw [Diffeomorph.coe_trans, comp_apply, h _ _ ((le_max_left _ _).trans_lt ht), hJ,
    hQ _ (by linarith [(le_max_right a (Q - c)).trans_lt ht]), add_neg_cancel_right]

/-- **Isomorphic fillings give the same difference.** -/
theorem delta_congr_right (A : Filling Y) {B B' : Filling Y} (F : Iso B B') :
    A.delta B = A.delta B' := by
  classical
  obtain ⟨G, hGo, a, hG⟩ := F.exists_exact
  let D := A.doubleGluing B'
  let g : B.carrier → (A.double B').carrier := D.inr ∘ G
  let f : A.carrier → (A.double B').carrier := fun x =>
    if x ∈ range A.endMap then g (A.flipMap B x) else D.inl x
  have hfend : ∀ t y, f (A.endMap (t, y)) = g (B.endMap (-t, y)) := fun t y => by
    simp [f]
  have hgl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ g := fun z =>
    IsLocalDiffeomorphAt.comp (𝓡 4) _ (G.isLocalDiffeomorph z)
      (A.isLocalDiffeomorph_inr_double B' _)
  have hgi : Injective g := D.inr_injective.comp G.injective
  have hgo : (-B.orientation).Preserves (A.double B').orientation g := fun z =>
    ((A.preserves_inr_double B') _).comp
      (Manifold.Orientation.preserves_neg_neg_iff.2 hGo z)
      ((A.isLocalDiffeomorph_inr_double B' _).contMDiffAt.mdifferentiableAt (by simp))
      (G.mdifferentiable (by simp) z)
  have hcore : ∀ x ∉ range A.endMap, ∀ᶠ z in 𝓝 x, f z = D.inl z := fun x hx => by
    obtain ⟨s, hs, hxs, hst⟩ := A.exists_core_nhd hx (-a)
    filter_upwards [hs.mem_nhds hxs] with z hz
    by_cases hzr : z ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hzr
      rw [hfend]
      show D.inr (G (B.endMap (-t, y))) = _
      rw [hG _ _ (by linarith [hst t y hz])]
      exact A.inr_endMap B' t y
    · exact if_neg hzr
  have hfl : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x => by
    by_cases hx : x ∈ range A.endMap
    · obtain ⟨p, rfl⟩ := hx
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (A.isLocalDiffeomorph_endMap p)
        (IsLocalDiffeomorphAt.comp (𝓡 4) _ (IsLocalDiffeomorphAt.comp (𝓡 4) _
          (isLocalDiffeomorph_flip p) (B.isLocalDiffeomorph_endMap _)) (hgl _))
        (Eventually.of_forall fun q => hfend q.1 q.2)
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (A.isLocalDiffeomorph_inl_double B' x) ((hcore x hx).mono fun z hz => hz.symm)
  have hfo : A.orientation.Preserves (A.double B').orientation f := fun x => by
    by_cases hx : x ∈ range A.endMap
    · refine ((hgo _).comp (A.preservesAt_flipMap B hx)
        ((hgl _).contMDiffAt.mdifferentiableAt (by simp))
        ((A.contMDiffAt_flipMap B hx).mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [A.isOpenEmbedding_endMap.isOpen_range.mem_nhds hx] with z hz
      exact (if_pos hz).symm
    · exact (A.preserves_inl_double B' x).congr_of_eventuallyEq
        ((hcore x hx).mono fun z hz => hz.symm)
  have hmeet : ∀ x z, f x = g z → x ∈ range A.endMap := fun x z h => by
    by_contra hx
    rw [show f x = D.inl x from if_neg hx] at h
    exact hx (D.inl_eq_inr_iff.1 h).1
  have hfi : Injective f := fun x x' h => by
    by_cases hx : x ∈ range A.endMap <;> by_cases hx' : x' ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hx
      obtain ⟨⟨t', y'⟩, rfl⟩ := hx'
      rw [hfend, hfend] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (B.injective_endMap (hgi h))
      rw [show t = t' from neg_inj.1 h1, show y = y' from h2]
    · exact absurd (hmeet x' _ (h.symm.trans (if_pos hx))) hx'
    · exact absurd (hmeet x _ (h.trans (if_pos hx'))) hx
    · rw [show f x = D.inl x from if_neg hx, show f x' = D.inl x' from if_neg hx'] at h
      exact D.inl_injective h
  refine delta_eq_mk_of_cover A B (A.double B') hfl hgl hfo hgo hfi hgi hfend hmeet
    (eq_univ_of_forall fun p => ?_)
  obtain ⟨x | z, rfl⟩ := D.surjective_proj p
  · by_cases hx : x ∈ range A.endMap
    · obtain ⟨⟨t, y⟩, rfl⟩ := hx
      refine .inr ⟨G.symm (B'.endMap (-t, y)), ?_⟩
      show D.inr (G (G.symm _)) = _
      rw [G.apply_symm_apply]
      exact A.inr_endMap B' t y
    · exact .inl ⟨x, if_neg hx⟩
  · exact .inr ⟨G.symm z, congrArg D.inr (G.apply_symm_apply z)⟩

/-- Isomorphic fillings give the same difference, on the left. -/
theorem delta_congr_left {A A' : Filling Y} (F : Iso A A') (B : Filling Y) :
    A.delta B = A'.delta B := by
  rw [← neg_inj, ← delta_symm, ← delta_symm, delta_congr_right B F]

end Filling

end BordismPresentation.Signature
