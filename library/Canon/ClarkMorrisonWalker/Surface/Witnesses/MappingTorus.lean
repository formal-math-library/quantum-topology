/-
Disorientations of the mapping torus of a diffeomorphism that reverses an orientation.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Stripes
import Canon.Lemmas.FurtherTheory.Disorientation.Descent
import Canon.Lemmas.Manifold3.MappingTorus.Basic

/-!
# The mapping torus of an orientation-reversing diffeomorphism

Let `f` be a diffeomorphism of an oriented manifold `S` that reverses the orientation.  Its mapping
torus has no orientation.  It has disorientations: cut along an odd number of parallel fibres, the
mapping torus is an odd number of copies of `S × [0, 1]`, and the orientations that alternate along
them fit the gluing map `f` at the end.

## Main definition

* `ClarkMorrisonWalker.SmoothSurface.mappingTorus`: this disorientation.

## Main result

* `ClarkMorrisonWalker.SmoothSurface.mem_seam_mappingTorus_iff`: its seam consists of the fibres.
-/

open Set Topology Module Manifold Filter FurtherTheory.Disorientation
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothSurface

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold J ∞ S] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

/-- The height on `S × ℝ` that has `k` integer levels on every unit interval. -/
def height (k : ℕ) (a : S × ℝ) : ℝ := k * a.2

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] in
theorem contMDiff_height (k : ℕ) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (height k : S × ℝ → ℝ) :=
  (contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] in
theorem mfderiv_height (k : ℕ) (a : S × ℝ) (v : TangentSpace (J.prod 𝓘(ℝ, ℝ)) a) :
    @Eq ℝ (mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (height k) a v) (k * v.2) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => k * t) a.2
      ((k : ℝ) • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) a.2).const_mul (k : ℝ)).hasMFDerivAt
  exact DFunLike.congr_fun (h1.comp a (hasMFDerivAt_snd a)).mfderiv v

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] in
/-- The height has no critical point and takes larger and smaller values near every point. -/
theorem height_regular {k : ℕ} (hk : 0 < k) (a : S × ℝ) :
    mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (height k) a ≠ 0 ∧
      a ∈ closure {b | height k a < height k b} ∧ a ∈ closure {b | height k b < height k a} := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : Continuous fun t : ℝ => (a.1, t) := by fun_prop
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := mfderiv_height (J := J) k a ((0 : E), (1 : ℝ))
    rw [h, mul_one] at h1
    exact hk'.ne h1
  · refine closure_mono ?_ (image_closure_subset_closure_image hc
      ⟨a.2, by rw [closure_Ioi]; exact self_mem_Ici, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact mul_lt_mul_of_pos_left ht hk'
  · refine closure_mono ?_ (image_closure_subset_closure_image hc
      ⟨a.2, by rw [closure_Iio]; exact self_mem_Iic, rfl⟩)
    rintro _ ⟨t, ht, rfl⟩
    exact mul_lt_mul_of_pos_left ht hk'

/-- The disorientation of `S × ℝ` by parallel copies of `S`, `k` of them on every unit interval. -/
def slices (oS : Manifold.Orientation J S) {k : ℕ} (hk : 0 < k) :
    Khovanov.DisorientedManifold (J.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  stripes (oS.prod Manifold3.realLine) (height k) (contMDiff_height k) fun a _ _ =>
    height_regular hk a

variable {f : S ≃ₘ^∞⟮J, J⟯ S} {π : S × ℝ → M}

omit [FiniteDimensional ℝ E'] [IsManifold I ∞ M] in
/-- The orientations of the slices, seen in the mapping torus, are invariant under the gluing: the
gluing map and the passage over an odd number of slices both reverse them. -/
theorem congr_stripesOrientation_eq {oS : Manifold.Orientation J S} (hf : oS.Reverses oS f)
    (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (hd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ π) {k : ℕ} (hk : Odd k) (a b : S × ℝ)
    (hab : π a = π b) :
    Orientation.congr (V := E × ℝ) (W := E') (diffEquiv hd a).toLinearEquiv
        (stripesOrientation (oS.prod Manifold3.realLine) (height k) a) =
      Orientation.congr (V := E × ℝ) (W := E') (diffEquiv hd b).toLinearEquiv
        (stripesOrientation (oS.prod Manifold3.realLine) (height k) b) := by
  obtain ⟨n, rfl⟩ := hπ.apply_eq_iff.1 hab
  refine (MappingTorusB.apply_shift_of_invariant f.toHomeomorph
    (f := fun a => Orientation.congr (V := E × ℝ) (W := E') (diffEquiv hd a).toLinearEquiv
      (stripesOrientation (oS.prod Manifold3.realLine) (height k) a)) (fun a => ?_) n a).symm
  have hr : (oS.prod Manifold3.realLine).PreservesAt (-(oS.prod Manifold3.realLine))
      (fun b : S × ℝ => (f b.1, b.2 + 1)) a := by
    have h := Manifold.Orientation.PreservesAt.prodMap (hf a.1)
      (Manifold3.preservesAt_realLine_add 1 a.2) (f.mdifferentiable (by simp) _)
      (((hasDerivAt_id a.2).add_const (1 : ℝ)).differentiableAt.mdifferentiableAt)
    rw [Manifold.Orientation.neg_prod] at h
    exact h
  have key := congr_diffEquiv_eq hd hr (((f.contMDiff.comp contMDiff_fst).prodMk
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)).mdifferentiable (by simp) a)
    (Filter.Eventually.of_forall fun b => hπ.apply_apply_add_one b.1 b.2)
  have hfl : ⌊height k (f a.1, a.2 + 1)⌋ = ⌊height k a⌋ + k := by
    rw [height, height, mul_add, mul_one]
    exact Int.floor_add_natCast _ _
  have hev : Even (⌊height k a⌋ + k) ↔ ¬ Even ⌊height k a⌋ := by
    rw [Int.even_add]
    have : ¬ Even (k : ℤ) := by simpa using hk
    tauto
  show Orientation.congr (V := E × ℝ) (W := E') (diffEquiv hd (f a.1, a.2 + 1)).toLinearEquiv
      (stripesOrientation (oS.prod Manifold3.realLine) (height k) (f a.1, a.2 + 1)) = _
  rw [stripesOrientation, stripesOrientation, hfl]
  simp only [hev]
  split_ifs with h
  · exact key.symm
  · refine Eq.symm ((Orientation.congr_neg (V := E × ℝ) (W := E') _ _).trans ?_)
    refine (congrArg Neg.neg key).trans ?_
    refine (Orientation.congr_neg (V := E × ℝ) (W := E') _ _).symm.trans ?_
    exact congrArg (Orientation.congr (V := E × ℝ) (W := E') (diffEquiv hd _).toLinearEquiv)
      (neg_neg (show _root_.Orientation ℝ (E × ℝ) (Fin (finrank ℝ (E × ℝ))) from
        (oS.prod Manifold3.realLine).toFun (f a.1, a.2 + 1)))

omit [FiniteDimensional ℝ E] [IsManifold J ∞ S] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] in
/-- The fringes of the slices, seen in the mapping torus, are invariant under the gluing, which
changes the height by a constant. -/
theorem preimage_stripesFringe_eq (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (hd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ π) (k : ℕ) (a b : S × ℝ) (hab : π a = π b) :
    (diffEquiv hd a).symm ⁻¹' stripesFringe (J.prod 𝓘(ℝ, ℝ)) (height k) a =
      (diffEquiv hd b).symm ⁻¹' stripesFringe (J.prod 𝓘(ℝ, ℝ)) (height k) b := by
  obtain ⟨n, rfl⟩ := hπ.apply_eq_iff.1 hab
  refine (MappingTorusB.apply_shift_of_invariant f.toHomeomorph
    (f := fun a => (diffEquiv hd a).symm ⁻¹' stripesFringe (J.prod 𝓘(ℝ, ℝ)) (height k) a)
    (fun a => ?_) n a).symm
  have hd1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + 1) a.2 :=
    ((hasDerivAt_id a.2).add_const (1 : ℝ)).differentiableAt.mdifferentiableAt
  have h2 : ∀ v : E × ℝ, mfderiv (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ))
      (fun b : S × ℝ => (f b.1, b.2 + 1)) a v = (mfderiv J J f a.1 v.1, v.2) := fun v => by
    have h := DFunLike.congr_fun (mfderiv_prodMap (f.mdifferentiable (by simp) a.1) hd1) v
    refine h.trans (Prod.ext rfl ?_)
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + 1) a.2
        (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (𝕜 := ℝ) a.2).add_const 1).hasMFDerivAt
    exact DFunLike.congr_fun h3.mfderiv v.2
  have h3 := diffEquiv_transition hd (((f.contMDiff.comp contMDiff_fst).prodMk
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_snd)).mdifferentiable (by simp) a)
    (Filter.Eventually.of_forall fun b => hπ.apply_apply_add_one b.1 b.2)
  ext w
  obtain ⟨v, rfl⟩ := (diffEquiv hd a).surjective w
  have h4 : (diffEquiv hd (f a.1, a.2 + 1)).symm (diffEquiv hd a v) = _ :=
    (diffEquiv hd (f a.1, a.2 + 1)).symm_apply_eq.2 (h3 v).symm
  have h5 : ∀ (b : S × ℝ) (u : E × ℝ), u ∈ stripesFringe (J.prod 𝓘(ℝ, ℝ)) (height k) b ↔
      (0 : ℝ) < k * u.2 := fun b u => by
    rw [← mfderiv_height (J := J) k b u]
    rfl
  refine (h5 (f a.1, a.2 + 1) _).trans (Iff.trans ?_ (h5 a _).symm)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  have h6 := congrArg Prod.snd (h4.trans (h2 v))
  exact iff_of_eq (congrArg (fun t : ℝ => 0 < k * t) h6)

/-- **The mapping torus of an orientation-reversing diffeomorphism is disoriented** by an odd number
of parallel fibres. -/
def mappingTorus {oS : Manifold.Orientation J S} (hf : oS.Reverses oS f)
    (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (hd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ π) {k : ℕ} (hk : Odd k) :
    Khovanov.DisorientedManifold I M :=
  descend (slices oS hk.pos) hd hπ.surjective
    (fun a b hab ha => by
      obtain ⟨n, rfl⟩ := hπ.apply_eq_iff.1 hab
      obtain ⟨m, hm⟩ := ha
      refine ⟨m + k * n, ?_⟩
      have h : height k a = k * a.2 := rfl
      have h' : height k (MappingTorusB.shift f.toHomeomorph n a) = k * (a.2 + n) := rfl
      rw [h', mul_add, ← h, hm]
      push_cast
      ring)
    (fun a b hab _ _ => congr_stripesOrientation_eq hf hπ hd hk a b hab)
    fun a b hab _ _ => preimage_stripesFringe_eq hπ hd k a b hab

/-- The seams of the disoriented mapping torus are the fibres at the heights `m / k`. -/
theorem mem_seam_mappingTorus_iff {oS : Manifold.Orientation J S} (hf : oS.Reverses oS f)
    (hπ : MappingTorusB.IsPresentation f.toHomeomorph π)
    (hd : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ π) {k : ℕ} (hk : Odd k) (x : S) (t : ℝ) :
    π (x, t) ∈ (mappingTorus hf hπ hd hk).seam ↔ ∃ m : ℤ, k * t = m :=
  mem_seam_descend_iff (x, t)

end ClarkMorrisonWalker.SmoothSurface
