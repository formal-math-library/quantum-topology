/-
What embeddings of the ball on a decorated sphere into itself leave of the ball.
-/
import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.DefectTQFT.Bord.ConeDomain
import Canon.Lemmas.DefectTQFT.Bord.ConeGerm
import Canon.Lemmas.DefectTQFT.Bord.ConeMove
import Canon.Lemmas.DefectTQFT.Bord.Proofs.RestCylinder
import Canon.Lemmas.DefectTQFT.Bord.Proofs.RestUnique

/-!
# Balls without smaller balls

An embedding of the ball on a decorated sphere into itself, defined on a slightly larger ball,
leaves one morphism from the sphere to itself.  Close to the apex the embedding is linear, and a
small ball is moved to the whole ball inside the image, so that the rest is an annulus: a mapping
cylinder of the sphere.  All shells arise in this way, and so the invariant states are the vectors
that these morphisms fix.

## Main results

* `FurtherTheory.PointDefects.existsUnique_isRest`: what is left of the ball is one morphism.
* `FurtherTheory.PointDefects.isShell_iff_exists_isRest`: these morphisms are the shells.
* `FurtherTheory.PointDefects.mem_invariantStates_iff_isRest`: the invariant states.
-/

open Set Topology DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect
open scoped CategoryTheory

universe u w

namespace FurtherTheory.PointDefects

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} (n + 1)}

section

variable {S : DefectObj D}

/-- What an embedding of the ball on a decorated sphere leaves of the ball is the mapping cylinder
of an automorphism of the sphere. -/
theorem exists_isRest_iso (hS : IsDefectSphere D.adjacency (i := 0) S.complex)
    (f : BallEmbedding S.complex) : ∃ e : Iso S.complex S.complex, ∀ U : DefectBordism S S,
      IsoAlong U.toPrebordism (Prebordism.cylinder S) e.toHomeomorph id → f.IsRest U := by
  obtain ⟨hf, hf1⟩ : IsOpenEmbedding f.toFun ∧ ∀ y, (f.toFun y).1 ∈ S.complex.cone (Iio 1) :=
    isOpenEmbedding_of_isDefectSphere hS f.isStratifiedEmbedding.isEmbedding
  have : Nonempty S.complex.Space := by
    obtain ⟨e⟩ := FurtherNotions.DefectData.nonempty_homeomorph_sphere hS
    exact ⟨e.symm ⟨EuclideanSpace.single ⟨0, by simp⟩ 1, mem_sphere_zero_iff_norm.2
      ((PiLp.norm_single ..).trans norm_one)⟩⟩
  obtain ⟨K, g, u, C, C', r, r₀, H, H', hr0, hr1, h0, h1, hgerm⟩ :=
    exists_germ f.ε_pos hf f.isStratifiedEmbedding.keepsAt
  obtain ⟨E, hE⟩ := exists_iso_of_isLinearChart H
  obtain ⟨E', hE'⟩ := exists_iso_of_isLinearChart H'
  obtain ⟨a, ha, ha'⟩ := exists_coneChart H (Iio (1 + f.ε))
  obtain ⟨Φ, hΦ, ⟨R, hR, hΦR⟩, hΦr⟩ := exists_move K hr0 hr1 f.ε_pos
  obtain ⟨Ψ, hΨ, hΨf, hΨo⟩ := Coordinates.exists_spread (hf.comp a.isOpenEmbedding).isOpenMap
    (f.isStratifiedEmbedding.comp ha') hΦ (Q := Subtype.val ⁻¹' K.cone (Iic R))
    (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_cone K R) fun y hy => by
      obtain ⟨x, t, h, h'⟩ := hy
      exact ⟨⟨y, x, t, lt_of_le_of_lt h hR, h'⟩, rfl⟩) fun x hx => hΦR x fun ⟨y, t, h, h'⟩ =>
        hx ⟨y, t, mem_Iic.2 (le_of_lt h), h'⟩
  -- the composite with the move takes a small ball linearly to the ball
  have key (x : K.Space) {t : ℝ} (h0t : 0 ≤ t) (ht : t ≤ 1) {p : S.complex.cone (Iic 1)}
      {q : S.complex.cone (Iio (1 + f.ε))} (hp : p.1 = r₀ • t • (C' x).1)
      (hq : q.1 = t • (C x).1) : Ψ p = f.toFun q := by
    have hy : t • x.1 ∈ K.cone (Iic 1) := ⟨x, t, ht, h0t, rfl⟩
    have hy' : t • x.1 ∈ K.cone (Iio (1 + f.ε)) :=
      ⟨x, t, lt_of_le_of_lt ht (lt_add_of_pos_right _ f.ε_pos), h0t, rfl⟩
    have hs (g : ℕ → ℕ → ℝ) : ∑ v ∈ K.vertexFinset, (t • x.1) v • g v = t • evalAt K g x := by
      simp only [evalAt, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]
    have hry : (fun v => r v * (t • x.1) v) ∈ K.cone (Iio (1 + f.ε)) := by
      refine mem_cone_of_ne_zero_iff hy (fun v => mul_nonneg (hr0 v).le (nonneg_of_mem_cone hy v))
        (fun v => by simp [(hr0 v).ne']) (lt_of_le_of_lt (Finset.sum_le_sum fun v _ =>
          mul_le_of_le_one_left (nonneg_of_mem_cone hy v) (hr1 v)) ((mem_cone_iff hy').1 hy'))
    have h2 := hΨf ⟨_, hry⟩
    rw [hΦr ⟨_, hy'⟩ ⟨_, hry⟩ hy fun v => rfl] at h2
    rw [show p = f.toFun (a ⟨_, hry⟩) from Subtype.ext (by
        rw [hgerm ⟨_, hy⟩ (a ⟨_, hry⟩) (ha _), hs, ← H'.eval, hp]),
      show q = a ⟨_, hy'⟩ from Subtype.ext (by rw [ha, hs, ← H.eval, hq])]
    exact h2
  refine ⟨E.symm.trans E', fun U hU => ?_⟩
  obtain ⟨j, hj, hjr, hji, hjo⟩ := exists_annulus_of_isoAlong hU h0 h1
  refine ⟨Ψ ∘ j, hΨ.comp hj, ?_, fun x z hz => ?_, fun x z y hz hy => ?_⟩
  · rw [range_comp, hjr, image_compl_eq Ψ.bijective]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, ⟨x, t, ht, h0t, hx⟩, rfl⟩
      have ht' : t / r₀ < 1 := (div_lt_one h0).2 ht
      have h0t' := div_nonneg h0t h0.le
      refine ⟨⟨_, C (C'.symm x), t / r₀, ht'.trans (lt_add_of_pos_right _ f.ε_pos), h0t', rfl⟩,
        ⟨_, _, ht', h0t', rfl⟩, (key (C'.symm x) h0t' ht'.le ?_ rfl).symm⟩
      rw [C'.apply_symm_apply, smul_smul, mul_div_cancel₀ _ h0.ne', hx]
    · rintro _ ⟨q, ⟨x, t, ht, h0t, hx⟩, rfl⟩
      have ht' : r₀ * t < r₀ := mul_lt_of_lt_one_right h0 ht
      refine ⟨⟨_, C' (C.symm x), r₀ * t, (ht'.trans h1).le, mul_nonneg h0.le h0t, rfl⟩,
        ⟨_, _, ht', mul_nonneg h0.le h0t, rfl⟩,
        key (C.symm x) h0t (le_of_lt ht) (mul_smul _ _ _) ?_⟩
      rw [C.apply_symm_apply, hx]
  · have hx := hjo x z hz
    refine (congrArg Subtype.val (hΨo _ ?_)).trans hx
    rintro ⟨y, hy⟩
    have := (mem_cone_iff (hf1 (a y))).1 (hf1 (a y))
    rw [show f.toFun (a y) = _ from hy, hx, x.2.2.2.2] at this
    exact lt_irrefl (1 : ℝ) this
  · refine key (C.symm x) zero_le_one le_rfl ?_ ?_
    · have he : E.toHomeomorph.symm x = C.symm x := E.toHomeomorph.injective (by
        rw [E.toHomeomorph.apply_symm_apply, hE, C.apply_symm_apply])
      rw [one_smul, hji x z hz]
      exact congrArg (r₀ • ·.1) ((hE' _).trans (congrArg C' he))
    · rw [one_smul, C.apply_symm_apply, hy]

/-- **What an embedding leaves of the ball is one morphism** from the sphere to itself. -/
theorem existsUnique_isRest (hS : IsDefectSphere D.adjacency (i := 0) S.complex)
    (f : BallEmbedding S.complex) : ∃! H : S ⟶ S, ∃ W, f.IsRest W ∧ W.toHom = H := by
  obtain ⟨e, he⟩ := exists_isRest_iso hS f
  obtain ⟨U, hU⟩ := exists_mapCylinder e
  exact ⟨U.toHom, ⟨U, he U hU, rfl⟩, fun _ ⟨W, hW, h⟩ => h ▸ hW.toHom_eq (he U hU)⟩

end

variable [IsEmpty (D.Label 0)] {S : PointSphere D}

/-- **The shells** on a decorated sphere are what the embeddings of the ball into itself leave of
the ball. -/
theorem isShell_iff_exists_isRest {H : S.1 ⟶ S.1} : IsShell S H ↔
    ∃ (f : BallEmbedding S.1.complex) (W : DefectBordism S.1 S.1), f.IsRest W ∧ W.toHom = H := by
  rw [ComplementaryLemmas.PointDefects.isShell_iff]
  constructor
  · rintro ⟨e, rfl⟩
    obtain ⟨U, hU⟩ := exists_mapCylinder e
    obtain ⟨f, hf⟩ := exists_isRest_cylinder e hU
    exact ⟨f, U, hf, toHom_eq_isoHom hU⟩
  · rintro ⟨f, W, hW, rfl⟩
    obtain ⟨e, he⟩ := exists_isRest_iso S.2 f
    obtain ⟨U, hU⟩ := exists_mapCylinder e
    exact ⟨e, (hW.toHom_eq (he U hU)).trans (toHom_eq_isoHom hU)⟩

/-- **The invariant states** are the vectors which are fixed by what the embeddings of the ball into
itself leave of the ball. -/
theorem mem_invariantStates_iff_isRest {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k}
    {ψ : Z.obj S.1} : ψ ∈ invariantStates Z S ↔
      ∀ (f : BallEmbedding S.1.complex) (W : DefectBordism S.1 S.1), f.IsRest W →
        (Z.map W.toHom).hom ψ = ψ :=
  ⟨fun h f W hW => h _ (isShell_iff_exists_isRest.2 ⟨f, W, hW, rfl⟩), fun h _ hH =>
    let ⟨f, W, hW, he⟩ := isShell_iff_exists_isRest.1 hH; he ▸ h f W hW⟩

end FurtherTheory.PointDefects
