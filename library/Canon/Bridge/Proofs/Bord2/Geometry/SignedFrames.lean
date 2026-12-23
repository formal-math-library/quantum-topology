/-
Orientations of manifolds mapped into signed submanifolds, read on signed frames.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Orientations read on signed frames

The signs of a signed submanifold with signs in `ℤˣ` orient its space.  A map from an oriented
manifold into this space preserves orientations at a point if the image of one frame there has the
sign with which the frame is positive, and then it does so for every frame.

## Main results

* `Canon.SignedSubmanifold.preservesAt_of_hasSign`: the criterion.
* `Canon.SignedSubmanifold.hasSign_of_preservesAt`: signed images of positive frames.
* `Canon.SignedSubmanifold.bijective_mfderiv_of_incl`: maps with immersed composite.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.SignedSubmanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}
  {P : SignedSubmanifold ℤˣ d V}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q]
  [ChartedSpace H Q] [IsManifold I 1 Q]

/-- An orientation or, for the sign `-1`, the reversed one. -/
def orientationOfSign {ι : Type*} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (o : _root_.Orientation ℝ W ι) (s : ℤˣ) : _root_.Orientation ℝ W ι :=
  if s = 1 then o else -o

/-- The image of the standard frame under a linear map of nonzero determinant is positive for the
orientation of the sign of the determinant. -/
theorem isPositiveFrame_signedOrientation
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (hA : LinearMap.det A ≠ 0) :
    IsPositiveFrame (signedOrientation d (if 0 < LinearMap.det A then 1 else -1))
      fun i => A (EuclideanSpace.basisFun (Fin d) ℝ (Fin.cast finrank_euclideanSpace_fin i)) := by
  set b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm) with hb
  have hv : (fun i => A (EuclideanSpace.basisFun (Fin d) ℝ
      (Fin.cast finrank_euclideanSpace_fin i))) = A ∘ b := by
    funext i
    simp [hb]
  have hdet : b.det (A ∘ b) = LinearMap.det A := by
    rw [Basis.det_comp, Basis.det_self, mul_one]
  rw [hv]
  split_ifs with h
  · rw [signedOrientation, if_pos rfl, euclideanOrientation, ← hb,
      Basis.isPositiveFrame_orientation, hdet]
    exact h
  · rw [signedOrientation, if_neg (by decide), euclideanOrientation, ← hb, Basis.orientation,
      isPositiveFrame_neg_rayOfNeZero, hdet]
    exact lt_of_le_of_ne (not_lt.1 h) hA

/-- Reversing both the orientation and the sign changes nothing. -/
theorem orientationOfSign_neg {ι : Type*} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (o : _root_.Orientation ℝ W ι) (s : ℤˣ) :
    orientationOfSign (-o) (-s) = orientationOfSign o s := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [orientationOfSign, if_neg (by decide), orientationOfSign, if_pos rfl]
    exact neg_neg o
  · rw [orientationOfSign, if_pos (neg_neg (1 : ℤˣ)), orientationOfSign, if_neg (by decide)]

/-- The standard frame at a point is positive for the orientation by the signs, reversed if its
sign is `-1`. -/
theorem isPositiveFrame_orientation (p : P.Space) :
    IsPositiveFrame
      (orientationOfSign ((Manifold.Orientation.ofOther P.orientation).toFun p) (P.frameSign p))
      fun i => EuclideanSpace.basisFun (Fin d) ℝ (Fin.cast finrank_euclideanSpace_fin i) := by
  have h := isPositiveFrame_signedOrientation (d := d) LinearMap.id (by simp)
  simp only [LinearMap.det_id, zero_lt_one, if_pos, LinearMap.id_apply] at h
  have heq : orientationOfSign (P.orientation.orient p) (P.frameSign p) =
      signedOrientation d 1 := by
    rw [orientation_orient]
    rcases Int.units_eq_one_or (P.frameSign p) with hf | hf <;>
      simp [hf, orientationOfSign, neg_signedOrientation]
  exact heq ▸ h

omit [IsManifold I 1 Q] in
/-- A map into the space of a signed submanifold is a local isomorphism on tangent spaces where
its composite with the inclusion is an immersion. -/
theorem bijective_mfderiv_of_incl {g : Q → P.Space} {q : Q}
    (hg : MDifferentiableAt I (𝓡 d) g q) (hd : finrank ℝ E = d)
    (hinj : Injective (mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) q)) :
    Bijective (mfderiv I (𝓡 d) g q) := by
  rw [mfderiv_comp q ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hg] at hinj
  have h : Injective (differential I (𝓡 d) g q) := Injective.of_comp hinj
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (differential I (𝓡 d) g q).toLinearMap)
      (hd.trans finrank_euclideanSpace_fin.symm)).1 h⟩

/-- A map into the space of a signed submanifold preserves orientations at a point if the image
of one frame there has the sign with which the frame is positive. -/
theorem preservesAt_of_hasSign {o : Manifold.Orientation I Q} {g : Q → P.Space} {q : Q}
    (hg : MDifferentiableAt I (𝓡 d) g q) (hd : finrank ℝ E = d) (b : Fin d → E) {s : ℤˣ}
    (hb : IsPositiveFrame (orientationOfSign (o.toFun q) s) fun i => b (Fin.cast hd i))
    (hsign : P.HasSign (P.incl (g q))
      (fun i => differential I 𝓘(ℝ, V) (P.incl ∘ g) q (b i)) s) :
    o.PreservesAt (Manifold.Orientation.ofOther P.orientation) g q := by
  rw [Manifold.Orientation.preservesAt_iff_other]
  set A := (differential I (𝓡 d) g q).toLinearMap with hAdef
  have hcomp : ∀ v, differential I 𝓘(ℝ, V) (P.incl ∘ g) q v = P.tangentMap (g q) (A v) := fun v =>
    DFunLike.congr_fun (mfderiv_comp q ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hg) v
  set e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  set B : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) := e.constr ℝ fun i => A (b i)
  have hBe : ∀ i, B (EuclideanSpace.basisFun (Fin d) ℝ i) = A (b i) := fun i => by
    rw [← OrthonormalBasis.coe_toBasis, Basis.constr_basis]
  have hli := (P.isTangentFrame hsign).2.1
  have hliB : LinearIndependent ℝ fun i => A (b i) :=
    LinearIndependent.of_comp (P.tangentMap (g q)).toLinearMap (by
      convert hli using 1
      funext i
      exact (hcomp (b i)).symm)
  have hB : LinearMap.det B ≠ 0 := by
    have h : e.det (fun i => A (b i)) = LinearMap.det B := by
      rw [← mul_one (LinearMap.det B), ← e.det_self, ← Basis.det_comp]
      congr 1
      funext i
      simp [B]
    rw [← h]
    exact ((e.is_basis_iff_det).1 ⟨hliB, hliB.span_eq_top_of_card_eq_finrank' (by simp)⟩).ne_zero
  have hs := hasSign_unique hsign (by
    have h := P.hasSign_tangentMap_comp (g q) B hB
    simp only [hBe, ← hcomp] at h
    exact h)
  -- the image of the frame is positive for the orientation at the image
  have hpos : IsPositiveFrame (orientationOfSign (P.orientation.orient (g q)) s)
      fun i => A (b (Fin.cast finrank_euclideanSpace_fin i)) := by
    have h := isPositiveFrame_signedOrientation B hB
    simp only [hBe] at h
    have heq : orientationOfSign (P.orientation.orient (g q)) s =
        signedOrientation d (if 0 < LinearMap.det B then 1 else -1) := by
      rw [hs, orientation_orient]
      rcases Int.units_eq_one_or (P.frameSign (g q)) with hf | hf <;>
        split_ifs <;> simp [hf, orientationOfSign, neg_signedOrientation]
    rw [heq]
    exact h
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  have hbij : Bijective A := by
    have hinj : Injective A := by
      have hli' : LinearIndependent ℝ fun i => b (Fin.cast hd i) :=
        (LinearIndependent.of_comp A hliB).comp _ (Fin.cast_injective hd)
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)
      have hspan := hli'.span_eq_top_of_card_eq_finrank' (by simp)
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (hspan.symm ▸ Submodule.mem_top : v ∈ Submodule.span ℝ (Set.range _))
      simp only [map_sum, map_smul] at hv
      have := Fintype.linearIndependent_iff.1 (hliB.comp _ (Fin.cast_injective hd)) c hv
      simp [this]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).1 hinj⟩
  have hkey : ∀ {o₁ : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
      {o₂ : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin d))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))))},
      IsPositiveFrame o₁ (fun i => b (Fin.cast hd i)) →
      IsPositiveFrame o₂ (fun i => A (b (Fin.cast finrank_euclideanSpace_fin i))) →
      PreservesOrientation A o₁ o₂ := by
    intro o₁ o₂ h₁ h₂
    refine (preservesOrientation_or_neg hbij o₁ o₂).resolve_right fun h => ?_
    obtain ⟨hf, hiff⟩ := h
    exact h₂.not_neg ((hiff _).1 h₁)
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [orientationOfSign, if_pos rfl] at hb hpos
    exact hkey hb hpos
  · rw [orientationOfSign, if_neg (by decide)] at hb hpos
    exact preservesOrientation_neg_iff.1 (hkey hb hpos)

/-- A map into the space of a signed submanifold which preserves orientations carries a positive
frame to a frame of sign `1` and a negative one to a frame of sign `-1`. -/
theorem hasSign_of_preservesAt {o : Manifold.Orientation I Q} {g : Q → P.Space} {q : Q}
    (hg : MDifferentiableAt I (𝓡 d) g q) (hd : finrank ℝ E = d) (b : Fin d → E) {s : ℤˣ}
    (hb : IsPositiveFrame (orientationOfSign (o.toFun q) s) fun i => b (Fin.cast hd i))
    (hframe : IsTangentFrame P.carrier (P.incl (g q))
      fun i => differential I 𝓘(ℝ, V) (P.incl ∘ g) q (b i))
    (hpres : o.PreservesAt (Manifold.Orientation.ofOther P.orientation) g q) :
    P.HasSign (P.incl (g q)) (fun i => differential I 𝓘(ℝ, V) (P.incl ∘ g) q (b i)) s := by
  obtain ⟨a, ha, -⟩ := P.existsUnique_hasSign hframe
  rcases eq_or_ne a s with rfl | hne
  · exact ha
  exfalso
  have hneg : a = -s := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      simp_all
  have h : (-o).PreservesAt (Manifold.Orientation.ofOther P.orientation) g q := by
    refine preservesAt_of_hasSign hg hd b ?_ ha
    have hop : (-o).toFun q = -(o.toFun q) := rfl
    subst hneg
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [orientationOfSign, if_pos rfl] at hb
      rw [orientationOfSign, if_neg (by decide)]
      exact (congrArg (fun r => IsPositiveFrame r (fun i => b (Fin.cast hd i)))
        (neg_neg (o.toFun q))).mpr hb
    · rw [orientationOfSign, if_neg (by decide)] at hb
      rw [orientationOfSign, neg_neg, if_pos rfl, hop]
      exact hb
  rw [Manifold.Orientation.preservesAt_iff_other] at h hpres
  refine hpres.not_neg (preservesOrientation_neg_iff.1 ?_)
  exact (congrArg (PreservesOrientation _ _)
    (neg_neg ((Manifold.Orientation.ofOther P.orientation).toFun (g q)))).mpr h

/-- A map into the space of a signed submanifold which preserves orientations and is immersed in
the ambient space carries every frame of the tangent space to a frame whose sign tells whether the
first is positive. -/
theorem exists_hasSign_of_preservesAt {o : Manifold.Orientation I Q} {g : Q → P.Space} {q : Q}
    (hg : MDifferentiableAt I (𝓡 d) g q) (hd : finrank ℝ E = d)
    (hinj : Injective (mfderiv I 𝓘(ℝ, V) (P.incl ∘ g) q)) (b : Basis (Fin d) ℝ E)
    (hpres : o.PreservesAt (Manifold.Orientation.ofOther P.orientation) g q) :
    ∃ s : ℤˣ, IsPositiveFrame (orientationOfSign (o.toFun q) s) (fun i => b (Fin.cast hd i)) ∧
      P.HasSign (P.incl (g q)) (fun i => differential I 𝓘(ℝ, V) (P.incl ∘ g) q (b i)) s := by
  have hpos : ∃ s : ℤˣ,
      IsPositiveFrame (orientationOfSign (o.toFun q) s) (fun i => b (Fin.cast hd i)) := by
    have hb : (fun i => b (Fin.cast hd i)) = ⇑(b.reindex (finCongr hd.symm)) :=
      funext fun i => by simp
    have h := isPositiveFrame_orientation_self (b.reindex (finCongr hd.symm))
    rw [← hb] at h
    rcases (b.reindex (finCongr hd.symm)).orientation_eq_or_eq_neg (o.toFun q) with ho | ho
    · exact ⟨1, by rw [orientationOfSign, if_pos rfl, ho]; exact h⟩
    · refine ⟨-1, ?_⟩
      rw [orientationOfSign, if_neg (by decide), ho]
      exact (congrArg (fun r => IsPositiveFrame r (fun i => b (Fin.cast hd i)))
        (neg_neg (b.reindex (finCongr hd.symm)).orientation)).mpr h
  obtain ⟨s, hs⟩ := hpos
  refine ⟨s, hs, hasSign_of_preservesAt hg hd b hs ⟨P.incl_mem _, ?_, fun i => ?_⟩ hpres⟩
  · exact b.linearIndependent.map' (differential I 𝓘(ℝ, V) (P.incl ∘ g) q).toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
  · rw [show differential I 𝓘(ℝ, V) (P.incl ∘ g) q = _ from
      mfderiv_comp q ((P.contMDiff_incl _).mdifferentiableAt (by simp)) hg]
    exact P.tangentMap_mem_span (g q) _

end Canon.SignedSubmanifold
