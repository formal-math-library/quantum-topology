/-
The juxtaposition of the state spaces of standard handlebodies on petal vectors.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.JuxtapositionMaps
import Canon.Bridge.Proofs.GilmerMasbaum.JuxtapositionNets

/-!
# Juxtaposition of standard handlebodies

Putting the standard handlebodies of genus `g` and `g'` side by side in that of genus `g + g'`
gives a bilinear map of state spaces.  It takes the vectors of two rows of petals to the vector of
the concatenated row closed by the tensor of the two morphisms, and two links coloured by powers
of `v` to such a link.

## Main results

* `Canon.BHMVPlanar.exists_juxtapose`.
-/

noncomputable section

open Set Function
open Canon.PlanarMatching (petalSize)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- Flat framed points where the coordinates are shifted are shifted. -/
theorem tangentMap_axisMap_image {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {s : ℝ} {S : Set (ℝ × ℝ)} (h : ∀ q ∈ S, u q.1 = q.1 + s ∧ v q.2 = q.2) :
    tangentMap (𝓡 3) (𝓡 3) (axisMap u v id) '' (framed (𝓡 3) (slabMap id) '' planarLift S) =
      framed (𝓡 3) (slabMap id) '' planarLift (axisShift s '' S) := by
  have hvert' : ∀ p : Space,
      fderiv ℝ (slabMap id) p Skein.vertical = (!₂[0, 0, 2] : Space) := fun p => by
    rw [fderiv_slabMap contDiff_id]
    ext i
    fin_cases i <;> simp [Skein.vertical]
  have hvert : ∀ p : Space, fderiv ℝ (axisMap u v id) (slabMap id p)
      (fderiv ℝ (slabMap id) p Skein.vertical) = (!₂[0, 0, 2] : Space) := fun p => by
    rw [hvert', fderiv_axisMap hu hv contDiff_id]
    ext i
    fin_cases i <;> simp
  have key : ∀ q ∈ S, tangentMap (𝓡 3) (𝓡 3) (axisMap u v id)
      (framed (𝓡 3) (slabMap id) ((!₂[q.1, q.2, 0] : Space), Skein.vertical)) =
      framed (𝓡 3) (slabMap id)
        ((!₂[(axisShift s q).1, (axisShift s q).2, 0] : Space), Skein.vertical) := by
    intro q hq
    obtain ⟨h₁, h₂⟩ := h q hq
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show axisMap u v id (slabMap id !₂[q.1, q.2, 0]) =
        slabMap id !₂[(axisShift s q).1, (axisShift s q).2, 0]
      ext i
      fin_cases i <;> simp [axisShift, h₁, h₂]
    · show mfderiv (𝓡 3) (𝓡 3) (axisMap u v id) _ (mfderiv (𝓡 3) (𝓡 3) (slabMap id) _ _) =
        mfderiv (𝓡 3) (𝓡 3) (slabMap id) _ _
      simp only [mfderiv_eq_fderiv]
      exact (hvert _).trans (hvert' _).symm
  ext z
  simp only [mem_image, Skein.Encircling.mem_planarLift]
  constructor
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, (key q hq).symm⟩
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, key q hq⟩

/-- The caps of a row in the levels of a longer one lie where the shifts of handlebodies act. -/
lemma shift_hyp_of_mem {g N : ℕ} {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)}
    (hN : petalSize a ≤ N) {u v : ℝ → ℝ} {s : ℝ}
    (hu : ∀ t ∈ Icc (9 / 5 : ℝ) (3 * g + 6 / 5), u t = t + s)
    (hv : ∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), v t = t) :
    ∀ q ∈ profileMap N '' rowCaps a D, u q.1 = q.1 + s ∧ v q.2 = q.2 := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨h₁, -⟩ := mem_rowCaps_bounds hq
  have h₂ := (profile_bounds hN (θ := 1) ⟨zero_le_one, le_rfl⟩ hq).1
  rw [sub_self, zero_mul, one_mul, zero_add, abs_le] at h₂
  exact ⟨hu _ ⟨h₁.1.le, h₁.2.le⟩, hv _ h₂⟩

/-- The moved link in space. -/
lemma support_inSpace_map {g G : ℕ} {F : Space → Space} (hF : ContDiff ℝ ∞ F)
    {f : standardHandlebodyUnion [g] → standardHandlebodyUnion [G]}
    (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hf : ∀ x, (f x : Space) = F x) (hfi : Injective f)
    (hfd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x))
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [G] → Space) ''
        (L.map hfs hfi hfd).support =
      tangentMap (𝓡 3) (𝓡 3) F '' (inSpace L).support := by
  simp only [inSpace, FramedLink.support_map, image_image]
  refine image_congr fun z _ => ?_
  rw [← tangentMap_comp_at z (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (hfs.mdifferentiableAt (by simp)), show Subtype.val ∘ f = F ∘ Subtype.val from funext hf,
    tangentMap_comp_at z (hF.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]

/-- **Juxtaposition.**  Side by side, the state spaces of two standard handlebodies map
bilinearly to that of the sum of the genera: petal vectors go to the petal vector of the tensor,
and the spans of the links coloured by powers of `v` into that span. -/
theorem exists_juxtapose (O : Subring ℂ) (A : ℂˣ) (δ : ℂ) {g g' : ℕ} (hg : 0 < g) (hg' : 0 < g') :
    ∃ J : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g'] →ₗ[ℂ]
        bhmvStateSpace ℂ A [g + g'],
      (∀ (a : Fin g → ℕ) (b : Fin g' → ℕ) (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
          (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)) (h0 : 0 + 0 = 0)
          (hn : petalSize a + petalSize b = petalSize (Fin.append a b)),
        J (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
          Submodule.mkQ _ (petalVector A δ (Fin.append a b)
            (TL.castHom h0 hn (TL.tensorHom δ f f')))) ∧
      ∀ x ∈ vLattice O A g, ∀ y ∈ vLattice O A g', J x y ∈ vLattice O A (g + g') := by
  obtain ⟨u, v, e, hes, hei, heo, hu, hv, huab, hvab, he, hex, her⟩ :=
    exists_juxtaposeEmbedding (R := ℂ) A (g := g) (p := 0) (G := g + g') hg (by omega)
  obtain ⟨u', v', e', hes', hei', heo', hu', hv', huab', hvab', he', hex', her'⟩ :=
    exists_juxtaposeEmbedding (R := ℂ) A (g := g') (p := g) (G := g + g') hg' le_rfl
  have hd : Disjoint (range e) (range e') := Set.disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => by
    have h₁ := (hex x).2
    have h₂ := (hex' y).1
    rw [hx] at h₁
    rw [hy] at h₂
    rw [Nat.cast_zero] at h₁
    linarith
  obtain ⟨J, hJ⟩ := exists_bilinear_of_union A hes hei heo hes' hei' heo' hd her her'
  refine ⟨J, fun a b f f' h0 hn => ?_,
    fun x hx y hy => mkQ_union_mem_vLattice hes hei heo hes' hei' heo' hd O A hJ hx hy⟩
  simp only [TL.tensorHom_eq]
  induction f using TL.hom_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsingle D r =>
  induction f' using TL.hom_induction with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsingle E r' =>
  simp only [map_smul, LinearMap.smul_apply, ← TL.tensorHom_eq, TL.tensorHom_diagram,
    TL.castHom_diagram]
  congr 2
  set N := petalSize (Fin.append a b) with hN
  obtain ⟨L, hL, hLv⟩ := exists_link_wideNet a D (N := N) (hn ▸ Nat.le_add_right _ _)
  obtain ⟨L', hL', hLv'⟩ := exists_link_wideNet b E (N := N) (hn ▸ Nat.le_add_left _ _)
  rw [hLv A δ, hLv' A δ, hJ, SkeinModule.union₂_mk]
  refine congrArg _ (petalVector_diagram ?_).symm
  rw [inSpace, FramedLink.support_map, FramedLink.support_union, image_union,
    support_inSpace_map (contDiff_axisMap hu hv contDiff_id) hes he,
    support_inSpace_map (contDiff_axisMap hu' hv' contDiff_id) hes' he', hL, hL',
    tangentMap_axisMap_image hu hv
      (shift_hyp_of_mem (hn ▸ Nat.le_add_right _ _) huab hvab),
    tangentMap_axisMap_image hu' hv'
      (shift_hyp_of_mem (hn ▸ Nat.le_add_left _ _) huab' hvab'),
    ← image_union, ← planarLift_union]
  refine congrArg (fun S => framed (𝓡 3) (slabMap id) '' planarLift S) ?_
  change _ = profileMap N '' rowCaps (Fin.append a b) ((D.tensor E).cast h0 hn)
  rw [capSets_append, image_union]
  simp only [Nat.cast_zero, mul_zero, image_image, axisShift, add_zero, profileMap, Prod.mk.eta]
  rfl

end Canon.BHMVPlanar

end
