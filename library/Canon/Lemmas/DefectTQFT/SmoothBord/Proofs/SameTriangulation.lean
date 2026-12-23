/-
Decorated bordisms triangulated by one bordism of complexes are equivalent.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts
import Canon.Lemmas.DefectTQFT.SmoothBord.SameComplex
import Canon.Lemmas.DefectTQFT.SmoothBord.Triangulation
import Canon.Lemmas.OrientedStratified.CollarExchange
import Canon.Lemmas.OrientedStratified.Proofs.StrataSmoothing

/-!
# Decorated bordisms triangulated by one bordism of complexes

Two decorated bordisms of dimension at most three that are triangulated by one bordism of complexes,
with the same triangulations of their ends, are equivalent.

Route: the two triangulations give a homeomorphism that keeps strata, orientations and labels and
agrees with the parametrisations of the ends.  After an isotopy it takes collars to collars
(`OrientedStratified.Bord.exists_isotopy_collar`), and after another one, which rests near the ends,
it is smooth along the strata (`OrientedStratified.Stratification.exists_isotopy_isIsoAt`).

## Main result

* `DefectTQFT.DecoratedBord.equiv_of_isTriangulation`
-/

open Set Topology Filter DecompositionSpace
open scoped unitInterval

noncomputable section

universe u v

namespace OrientedStratified

variable {n : ℕ} {M N : Closed.{u} n}

/-- A homeomorphism that agrees with the parametrisations of the ends respects the interior. -/
theorem Bord.mem_interior_iff {W W' : Bord M N} (g : W.carrier ≃ₜ W'.carrier)
    (hin : ∀ y, g (W.inMap (y, halfLineZero)) = W'.inMap (y, halfLineZero))
    (hout : ∀ y, g (W.outMap (y, halfLineZero)) = W'.outMap (y, halfLineZero)) (x : W.carrier) :
    g x ∈ W'.strat.interior ↔ x ∈ W.strat.interior := by
  rw [← not_iff_not, ← mem_compl_iff, ← mem_compl_iff, W.boundary_eq, W'.boundary_eq]
  refine or_congr (exists_congr fun y => ?_) (exists_congr fun y => ?_)
  · exact (iff_of_eq (congrArg (· = g x) (hin y).symm)).trans g.injective.eq_iff
  · exact (iff_of_eq (congrArg (· = g x) (hout y).symm)).trans g.injective.eq_iff

/-- Points near one of small height have small height. -/
theorem eventually_snd_lt {Z : Type*} [TopologicalSpace Z] {p : Z × (Ici 0 : Set ℝ)} {δ : ℝ}
    (hp : (p.2 : ℝ) < δ) : ∀ᶠ q : Z × (Ici 0 : Set ℝ) in 𝓝 p, (q.2 : ℝ) < δ :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds hp

/-- A map that takes the collars of one bordism to those of another near the ends is there an
isomorphism. -/
theorem Bord.isOrientedIsoAt_of_collar {W W' : Bord M N} {f : W.carrier → W'.carrier} {δ : ℝ}
    (hin : ∀ p, (p.2 : ℝ) < δ → f (W.inMap p) = W'.inMap p)
    (hout : ∀ p, (p.2 : ℝ) < δ → f (W.outMap p) = W'.outMap p) :
    (∀ p, (p.2 : ℝ) < δ → W.strat.IsOrientedIsoAt W'.strat f (W.inMap p)) ∧
      ∀ p, (p.2 : ℝ) < δ → W.strat.IsOrientedIsoAt W'.strat f (W.outMap p) :=
  ⟨fun p hp => (W.inCollar.isOrientedIsoAt p).of_comp_right
      ((W'.inCollar.isOrientedIsoAt p).congr ((eventually_snd_lt hp).mono hin)),
    fun p hp => (W.outCollar.isOrientedIsoAt p).of_comp_right
      ((W'.outCollar.isOrientedIsoAt p).congr ((eventually_snd_lt hp).mono hout))⟩

end OrientedStratified

namespace DefectTQFT

open OrientedStratified Stratification

variable {n : ℕ} {D : DefectData.{u} (n + 1)} {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label}
  {M N : DefectObj D} {X Y : DecoratedClosed F}

/-- An isotopy that keeps the strata of a decorated bordism keeps the labels. -/
theorem DecoratedBord.label_slice (B : DecoratedBord X Y) {O : Set B.carrier}
    {Φ : SupportedIsotopy B.carrier O} (hΦ : Φ.Keeps B.strat.skeleton) (t : I) (x : B.carrier) :
    B.label (Φ.slice t x) = B.label x := by
  have hs : ∀ t, Φ.slice t x ∈ B.strat.stratum (B.label x).1 := fun t =>
    (mem_stratum_iff (fun i => hΦ t i x) _).2 (B.mem_stratum x)
  have hl : IsLocallyConstant fun t => B.label (Φ.slice t x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => Tendsto.eventually
      (tendsto_nhdsWithin_iff.2 ⟨((Φ.track.continuous.comp
        (continuous_id.prodMk continuous_const)).snd).continuousAt, Eventually.of_forall hs⟩)
      (B.eventually_label_eq (hs t))
  rw [hl.apply_eq_of_preconnectedSpace t 0, Φ.slice_zero]

/-- **Decorated bordisms triangulated by one complex.**  Two decorated bordisms of dimension at most
three that are triangulated by one bordism of complexes, with the same triangulations of the ends,
are equivalent. -/
theorem DecoratedBord.equiv_of_isTriangulation (hn : n + 1 ≤ 3) {a : M.complex.Space ≃ₜ X.carrier}
    {b : N.complex.Space ≃ₜ Y.carrier} {W : Prebordism M N} {B B' : DecoratedBord X Y} {h h'}
    (hh : W.IsTriangulation B.toLabelledBord a b h)
    (hh' : W.IsTriangulation B'.toLabelledBord a b h') :
    B.toLabelledBord.Equiv B'.toLabelledBord := by
  let g := h.symm.trans h'
  have hgl : ∀ x, B'.label (g x) = B.label x := fun x => by
    have h1 := hh.labelAt_eq (h.symm x)
    rw [h.apply_symm_apply] at h1
    exact Option.some_inj.1 ((hh'.labelAt_eq (h.symm x)).symm.trans h1)
  have hin : ∀ y, g (B.inMap (y, halfLineZero)) = B'.inMap (y, halfLineZero) := fun y => by
    have h1 := hh.symm_in (a.symm y)
    have h2 := hh'.symm_in (a.symm y)
    rw [a.apply_symm_apply] at h1 h2
    exact h'.eq_symm_apply.1 (Subtype.ext (h1.trans h2.symm))
  have hout : ∀ y, g (B.outMap (y, halfLineZero)) = B'.outMap (y, halfLineZero) := fun y => by
    have h1 := hh.symm_out (b.symm y)
    have h2 := hh'.symm_out (b.symm y)
    rw [b.apply_symm_apply] at h1 h2
    exact h'.eq_symm_apply.1 (Subtype.ext (h1.trans h2.symm))
  have htop : ∀ x, B.strat.IsTopIsoAt B'.strat g x :=
    StratifiedComplex.IsLabelledTriangulation.isTopIsoAt hh.toIsLabelledTriangulation
      (fun x => ⟨_, rfl, B.mem_stratum x⟩) hh'.toIsLabelledTriangulation
      (fun x => ⟨_, rfl, B'.mem_stratum x⟩) fun j x y hxy => by
        rw [B.neat j x, B'.neat j y, ← hxy]
        exact (Bord.mem_interior_iff (W := B.toBord) (W' := B'.toBord) g hin hout x).symm
  -- the collars correspond after an isotopy
  have hgl' : ∀ y, B.label (g.symm y) = B'.label y := fun y => by
    rw [← hgl, g.apply_symm_apply]
  obtain ⟨Φ, hΦl, δ, hδ, hΦin, hΦout⟩ := Bord.exists_isotopy_collar (W := B.toBord)
    (W' := B'.toBord) g (ℓ := B.label) hin hout
    (fun y t => (B.label_in _).trans (B.label_in (y, halfLineZero)).symm)
    (fun y t => (B.label_out _).trans (B.label_out (y, halfLineZero)).symm)
    (fun y t => (hgl' _).trans ((B'.label_in _).trans ((hgl' _).trans
      (B'.label_in (y, halfLineZero))).symm))
    fun y t => (hgl' _).trans ((B'.label_out _).trans ((hgl' _).trans
      (B'.label_out (y, halfLineZero))).symm)
  have hΦk : Φ.Keeps B.strat.skeleton := fun t i x => by
    have h1 := B.mem_stratum (Φ.slice t x)
    rw [hΦl] at h1
    rw [B.strat.mem_skeleton_iff h1, B.strat.mem_skeleton_iff (B.mem_stratum x)]
  let g₁ := (Φ.slice 1).trans g
  have hc := Bord.isOrientedIsoAt_of_collar (W := B.toBord) (W' := B'.toBord) (f := g₁) hΦin hΦout
  -- near the ends nothing has to be done
  let A : Set B.carrier := B.inMap '' {p | (p.2 : ℝ) ≤ δ / 2} ∪ B.outMap '' {p | (p.2 : ℝ) ≤ δ / 2}
  have hA : IsClosed A :=
    ((isCompact_below _).image B.inCollar.isOpenEmbedding.continuous).isClosed.union
      ((isCompact_below _).image B.outCollar.isOpenEmbedding.continuous).isClosed
  have hAi : ∀ x ∉ A, x ∈ B.strat.interior := fun x hx => by
    by_contra hx'
    rcases B.boundary_eq.subset hx' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [hx (.inl ⟨_, (half_pos hδ).le, rfl⟩), hx (.inr ⟨_, (half_pos hδ).le, rfl⟩)]
  have hAn : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, B.strat.IsIsoAt B'.strat g₁ y := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [← B.inCollar.isOpenEmbedding.map_nhds_eq, eventually_map]
      exact (eventually_snd_lt (lt_of_le_of_lt hp (half_lt_self hδ))).mono fun q hq =>
        (hc.1 q hq).2
    · rw [← B.outCollar.isOpenEmbedding.map_nhds_eq, eventually_map]
      exact (eventually_snd_lt (lt_of_le_of_lt hp (half_lt_self hδ))).mono fun q hq =>
        (hc.2 q hq).2
  have hg₁ : ∀ x, B.strat.IsTopIsoAt B'.strat g₁ x := fun x => by
    by_cases hx : x ∈ B.strat.interior
    · exact IsTopIsoAt.comp_isotopy (A := B.strat.interiorᶜ) B.strat.isOpen_interior.isClosed_compl
        (fun j x hx hxA => (B.neat j ⟨x, hx⟩).2 (not_not.1 hxA)) htop
        (Φ := Manifold3.SmoothUniqueness.supportedIsotopyMono Φ (compl_compl _).ge) hΦk
        (not_not.2 hx)
    · exact (hAn x (by_contra fun h => hx (hAi x h))).self_of_nhds.isTopIsoAt
  obtain ⟨Ψ, hΨk, -, hΨ⟩ := exists_isotopy_isIsoAt hn g₁ hg₁ hA hAn fun x hx =>
    B.isProductAt (hAi x hx)
  refine ⟨(Ψ.slice 1).trans g₁, ⟨hΨ, δ / 2, half_pos hδ, fun p hp => ?_, fun p hp => ?_⟩,
    fun x => ?_⟩
  · exact (congrArg g₁ (Ψ.slice_of_notMem 1 fun h => h (.inl ⟨p, hp.le, rfl⟩))).trans
      (hΦin p (hp.trans (half_lt_self hδ)))
  · exact (congrArg g₁ (Ψ.slice_of_notMem 1 fun h => h (.inr ⟨p, hp.le, rfl⟩))).trans
      (hΦout p (hp.trans (half_lt_self hδ)))
  · exact (hgl _).trans ((hΦl _ _).trans (B.label_slice hΨk 1 x))

end DefectTQFT
