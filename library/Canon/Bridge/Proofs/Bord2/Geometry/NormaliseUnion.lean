/-
Normalisation commutes with disjoint unions.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Normalised
import Canon.Other.Proofs.TQFT.Extended.CellUnion

/-!
# Normalisation of disjoint unions

Disjoint unions are made by tags of the position, which normalisation does not touch.

## Main results

* `Bridge.Bord2.normalise_disjUnion`: for Moore bordisms.
* `Bridge.Bord2.normaliseSurface_disjUnion`: for 2-bordisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}

/-- A smooth map of the line, times a space, is smooth. -/
theorem contDiff_prodRefl {f : ℝ ≃ₜ ℝ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (f.prodCongr (Homeomorph.refl V)) :=
  h.prodMap contDiff_id

/-- The inverse of a smooth change of the line, times a space, is smooth. -/
theorem contDiff_prodRefl_symm {f : ℝ ≃ₜ ℝ} (h : ContDiff ℝ ∞ f.symm) :
    ContDiff ℝ ∞ (f.prodCongr (Homeomorph.refl V)).symm :=
  h.prodMap contDiff_id

/-- The differential of a change of the line, times a space. -/
theorem fderiv_prodRefl_symm {f : ℝ ≃ₜ ℝ} (h : ContDiff ℝ ∞ f.symm) (q w : ℝ × V) :
    fderiv ℝ (f.prodCongr (Homeomorph.refl V)).symm q w = (fderiv ℝ f.symm q.1 w.1, w.2) :=
  DFunLike.congr_fun
    (((h.differentiable (by simp) q.1).hasFDerivAt).prodMap q (hasFDerivAt_id q.2)).fderiv w

/-- Taking images commutes with diffeomorphisms of the line. -/
theorem Retractable.map_transport_line (G : Retractable V V')
    {A : SignedSubmanifold ε d (ℝ × V)} {f : ℝ ≃ₜ ℝ} (h : ContDiff ℝ ∞ f)
    (h' : ContDiff ℝ ∞ f.symm) (hA : A.carrier ⊆ G.prodId.source)
    (hA' : (A.transport (f.prodCongr (Homeomorph.refl V)) (contDiff_prodRefl h)
      (contDiff_prodRefl_symm h')).carrier ⊆ G.prodId.source) :
    (A.map G.prodId hA).transport (f.prodCongr (Homeomorph.refl V')) (contDiff_prodRefl h)
        (contDiff_prodRefl_symm h') =
      (A.transport (f.prodCongr (Homeomorph.refl V)) (contDiff_prodRefl h)
        (contDiff_prodRefl_symm h')).map G.prodId hA' := by
  set e := f.prodCongr (Homeomorph.refl V)
  set e' := f.prodCongr (Homeomorph.refl V')
  have hcomm : ∀ x : ℝ × V, e'.symm (G.prodId.toFun x) = G.prodId.toFun (e.symm x) := fun _ => rfl
  refine eq_of_agreeOn_univ (agreeOn_of_hasSign isOpen_univ (fun q _ => ?_) fun q _ hq => ?_)
  · constructor
    · intro hq
      obtain ⟨x, hx, hxq⟩ := (mem_transport _ _ _ _ q).1 hq
      refine ⟨e x, (mem_transport _ _ _ _ _).2 ((e.symm_apply_apply x).symm ▸ hx),
        ?_⟩
      exact e'.symm.injective ((hcomm (e x)).trans (by rw [e.symm_apply_apply]; exact hxq))
    · rintro ⟨y, hy, rfl⟩
      exact (mem_transport _ _ _ _ _).2 ⟨_, (mem_transport _ _ _ _ y).1 hy, (hcomm y).symm⟩
  · obtain ⟨x, hx, hxq⟩ := (mem_transport _ _ _ _ q).1 hq
    have hy : e x ∈ (A.transport e (contDiff_prodRefl h) (contDiff_prodRefl_symm h')).carrier :=
      (mem_transport _ _ _ _ _).2 ((e.symm_apply_apply x).symm ▸ hx)
    obtain ⟨v, a, hv⟩ := exists_hasSign _ hy
    have hqy : G.prodId.toFun (e x) = q :=
      e'.symm.injective ((hcomm (e x)).trans (by rw [e.symm_apply_apply]; exact hxq))
    refine ⟨_, a, ?_, hqy ▸ G.prodId.hasSign_map_apply hA' hv⟩
    have hv' := (hasSign_transport _ _ _ _ _ _ _).1 hv
    rw [hasSign_transport, ← hqy, hcomm]
    refine (congrArg (fun w => (A.map G.prodId hA).HasSign (G.prodId.toFun (e.symm (e x))) w a)
      ?_).mpr (G.prodId.hasSign_map_apply hA hv')
    funext i
    simp only [Function.comp_apply]
    rw [fderiv_prodRefl_symm h', G.fderiv_prodId (hA' hy).2,
      G.fderiv_prodId (hA (A.isTangentFrame hv').1).2, fderiv_prodRefl_symm h']
    rfl

/-- Diffeomorphisms of the line commute with unions. -/
theorem Tagging.transport_line_union (T : Tagging V V') (A B : SignedSubmanifold ε d (ℝ × V))
    (f : ℝ ≃ₜ ℝ) (h : ContDiff ℝ ∞ f) (h' : ContDiff ℝ ∞ f.symm) :
    (T.prodId.union A B).transport (f.prodCongr (Homeomorph.refl V')) (contDiff_prodRefl h)
        (contDiff_prodRefl_symm h') =
      T.prodId.union
        (A.transport (f.prodCongr (Homeomorph.refl V)) (contDiff_prodRefl h)
          (contDiff_prodRefl_symm h'))
        (B.transport (f.prodCongr (Homeomorph.refl V)) (contDiff_prodRefl h)
          (contDiff_prodRefl_symm h')) := by
  refine T.prodId.eq_union ?_ ?_ ?_
  · intro q hq
    rcases (mem_transport _ _ _ _ q).1 hq with hq | hq
    exacts [Or.inl ⟨trivial, (T.prodId.mem_target_left hq).2⟩,
      Or.inr ⟨trivial, (T.prodId.mem_target_right hq).2⟩]
  · refine (((T.prodId.agreeOn_union_left A B).transport _ _ _).mono
      fun q hq => ⟨trivial, hq.2⟩).trans ?_
    rw [show (A.map T.prodId.left (T.prodId.subset_left A)).transport
      (f.prodCongr (Homeomorph.refl V')) (contDiff_prodRefl h) (contDiff_prodRefl_symm h') = _
        from T.left.map_transport_line h h' _ _]
    exact .refl _ _
  · refine (((T.prodId.agreeOn_union_right A B).transport _ _ _).mono
      fun q hq => ⟨trivial, hq.2⟩).trans ?_
    rw [show (B.map T.prodId.right (T.prodId.subset_right B)).transport
      (f.prodCongr (Homeomorph.refl V')) (contDiff_prodRefl h) (contDiff_prodRefl_symm h') = _
        from T.right.map_transport_line h h' _ _]
    exact .refl _ _

end Canon.SignedSubmanifold

namespace Bridge.Bord2

open Canon SignedSubmanifold

variable {ε : Type*} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

/-- The normalised disjoint union of two Moore bordisms is the union of their normalisations. -/
theorem normalise_disjUnion (M : MooreBordism X Y) (N : MooreBordism X' Y') :
    (normalise (M.disjUnion N)).toSubmanifold =
      pointTags.prodId.union (normalise M).toSubmanifold (normalise N).toSubmanifold := by
  set r := max M.length N.length + 1
  obtain ⟨E, hE⟩ := exists_isNormaliser r
  rw [normalise_eq (M.disjUnion N) hE le_rfl,
    normalise_eq M hE (show M.length + 1 ≤ r by linarith [le_max_left M.length N.length]),
    normalise_eq N hE (show N.length + 1 ≤ r by linarith [le_max_right M.length N.length])]
  exact pointTags.transport_line_union M.toSubmanifold N.toSubmanifold hE.homeo hE.contDiff_homeo
    hE.contDiff_homeo_symm

/-- The normalised disjoint union of two 2-bordisms is the union of their normalisations. -/
theorem normaliseSurface_disjUnion {M N : MooreBordism X Y} {M' N' : MooreBordism X' Y'}
    (S : Canon.TwoBordism M N) (T : Canon.TwoBordism M' N') :
    (normaliseSurface (S.disjUnion T)).toSubmanifold = pointTags.prodId.prodId.union
      (normaliseSurface S).toSubmanifold (normaliseSurface T).toSubmanifold := by
  obtain ⟨R₁, h₁⟩ := exists_isBoxed S
  obtain ⟨R₂, h₂⟩ := exists_isBoxed T
  obtain ⟨R₃, h₃⟩ := exists_isBoxed (S.disjUnion T)
  set R := max R₃ (max R₁ R₂)
  obtain ⟨E, hE⟩ := exists_isNormaliser (R + 1)
  rw [normaliseSurface_eq (h₃.mono (le_max_left _ _)) hE le_rfl,
    normaliseSurface_eq (h₁.mono ((le_max_left _ _).trans (le_max_right _ _))) hE le_rfl,
    normaliseSurface_eq (h₂.mono ((le_max_right _ _).trans (le_max_right _ _))) hE le_rfl]
  exact pointTags.transport_planeProd_union S.toSubmanifold T.toSubmanifold
    (θ := hE.homeo.prodCongr hE.homeo) (hE.contDiff_homeo.prodMap hE.contDiff_homeo)
    (hE.contDiff_homeo_symm.prodMap hE.contDiff_homeo_symm)

end Bridge.Bord2
