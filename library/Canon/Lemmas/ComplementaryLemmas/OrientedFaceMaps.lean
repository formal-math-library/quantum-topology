import Canon.Lemmas.ComplementaryLemmas.OrientedFace
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Oriented faces and maps

## Main results

* `ComplementaryLemmas.OrientedFace.diffeomorph_comp`, `ComplementaryLemmas.OrientedFace.comp`: oriented faces
  followed by a diffeomorphism and preceded by a map that preserve orientation.
* `ComplementaryLemmas.OrientedFace.prod`: products of an oriented face with an oriented manifold.
* `ComplementaryLemmas.OrientedFace.prodMk_left`: the ends of a cylinder.
-/

open Function Manifold Module Set Topology
open scoped ContDiff Manifold

namespace ComplementaryLemmas.OrientedFace

section LinearAlgebra

variable {V F : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup F] [Module ℝ F]

/-- A basis has the opposite of an orientation exactly when it does not have the orientation. -/
theorem orientation_eq_neg_iff {n : ℕ} (b : Basis (Fin n) ℝ V)
    (o : _root_.Orientation ℝ V (Fin n)) : b.orientation = -o ↔ b.orientation ≠ o :=
  ⟨fun h h' ↦ Module.Ray.ne_neg_self _ (h'.symm.trans h), fun h ↦ by
    rw [(b.orientation_ne_iff_eq_neg o).1 h.symm]
    exact (neg_neg b.orientation).symm⟩

/-- A basis has the image of an orientation exactly when its preimage has the orientation. -/
theorem orientation_map_symm_iff {m n : ℕ} (h : m = n) (B : V ≃ₗ[ℝ] F) (c : Basis (Fin n) ℝ F)
    (o : _root_.Orientation ℝ V (Fin m)) :
    ((c.map B.symm).reindex (finCongr h.symm)).orientation = o ↔ c.orientation =
      _root_.Orientation.reindex ℝ F (finCongr h) (_root_.Orientation.map (Fin m) B o) := by
  subst h
  have h1 : (c.map B.symm).reindex (finCongr rfl) = c.map B.symm :=
    Basis.eq_of_apply_eq fun i ↦ by simp
  have h2 (o : _root_.Orientation ℝ F (Fin m)) :
      _root_.Orientation.reindex ℝ F (finCongr rfl) o = o := by
    induction o using Module.Ray.ind with
    | h v hv => rfl
  rw [h1, h2, Basis.orientation_map, ← Orientation.map_symm, Equiv.symm_apply_eq]

/-- The image of a basis has the image of an orientation exactly when the basis has the
orientation. -/
theorem orientation_map_iff {m n : ℕ} (h : m = n) (B : V ≃ₗ[ℝ] F) (b : Basis (Fin m) ℝ V)
    (o : _root_.Orientation ℝ V (Fin m)) :
    ((b.map B).reindex (finCongr h)).orientation =
      _root_.Orientation.reindex ℝ F (finCongr h) (_root_.Orientation.map (Fin m) B o) ↔
        b.orientation = o := by
  rw [Basis.orientation_reindex, Basis.orientation_map, Equiv.apply_eq_iff_eq,
    Equiv.apply_eq_iff_eq]

/-- Two bases of a hyperplane have the same orientation exactly when they have after vectors on the
same side of it are put first. -/
theorem orientation_iff_of_cons {m n : ℕ} (h : m + 1 = n) (L : V →ₗ[ℝ] F)
    {b b' : Basis (Fin m) ℝ V} {c c' : Basis (Fin n) ℝ F}
    (hc : ∀ i : Fin m, c (Fin.cast h i.succ) = L (b i))
    (hc' : ∀ i : Fin m, c' (Fin.cast h i.succ) = L (b' i)) {r : ℝ} (hr : 0 < r) {u : V}
    (h0 : c (Fin.cast h 0) = r • c' (Fin.cast h 0) + L u) :
    b.orientation = b'.orientation ↔ c.orientation = c'.orientation := by
  subst h
  simp only [Fin.cast_refl, id] at hc hc' h0
  have hL0 (v : V) : c'.repr (L v) 0 = 0 := by
    refine LinearMap.congr_fun (b'.ext (f₁ := (c'.coord 0).comp L) (f₂ := 0) fun i ↦ ?_) v
    simp [← hc']
  have hLs (v : V) (i : Fin m) : c'.repr (L v) i.succ = b'.repr v i := by
    refine LinearMap.congr_fun (b'.ext (f₁ := (c'.coord i.succ).comp L) (f₂ := b'.coord i)
      fun j ↦ ?_) v
    simp [← hc', Finsupp.single_apply, Fin.succ_inj]
  have hdet : c'.det c = r * b'.det b := by
    rw [Basis.det_apply, Basis.det_apply, Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp only [Basis.toMatrix_apply, h0, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        hL0, Basis.repr_self, Finsupp.single_eq_same]
      have : (c'.toMatrix c).submatrix Fin.succ (Fin.succAbove 0) = b'.toMatrix b := by
        ext i j
        simp [Basis.toMatrix_apply, hc, hLs]
      rw [this]
      simp
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
      simp [Basis.toMatrix_apply, hc, hL0]
    · simp
  rw [eq_comm, b'.orientation_eq_iff_det_pos, eq_comm, c'.orientation_eq_iff_det_pos, hdet,
    mul_pos_iff_of_pos_left hr]

/-- A basis of a hyperplane is completed by a vector outside of it. -/
theorem exists_basis_cons [FiniteDimensional ℝ F] (h : finrank ℝ V + 1 = finrank ℝ F)
    {L : V →ₗ[ℝ] F} (hL : Injective L) {ν : F} (hν : ν ∉ LinearMap.range L)
    (b : Basis (Fin (finrank ℝ V)) ℝ V) :
    ∃ c : Basis (Fin (finrank ℝ F)) ℝ F, c (Fin.cast h 0) = ν ∧
      ∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = L (b i) := by
  have hli : LinearIndependent ℝ (Fin.cons ν (L ∘ b) : Fin (finrank ℝ V + 1) → F) := by
    refine linearIndependent_finCons.2
      ⟨b.linearIndependent.map' L (LinearMap.ker_eq_bot.2 hL), fun hmem ↦ hν ?_⟩
    rwa [range_comp, Submodule.span_image, b.span_eq, Submodule.map_top] at hmem
  let c := basisOfLinearIndependentOfCardEqFinrank hli (by simpa using h)
  have hc (i) : c i = (Fin.cons ν (L ∘ b) : Fin (finrank ℝ V + 1) → F) i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) i
  refine ⟨c.reindex (finCongr h), ?_, fun i ↦ ?_⟩
  · rw [Basis.reindex_apply, show (finCongr h).symm (Fin.cast h 0) = 0 from rfl, hc, Fin.cons_zero]
  · rw [Basis.reindex_apply, show (finCongr h).symm (Fin.cast h i.succ) = i.succ from rfl, hc,
      Fin.cons_succ, comp_apply]

/-- The rule that a vector comes first is kept by products with an oriented space from the right. -/
theorem orientation_prod_iff {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ U] {L : V →ₗ[ℝ] F} (hL : Injective L)
    (h : finrank ℝ V + 1 = finrank ℝ F) (h' : finrank ℝ (V × U) + 1 = finrank ℝ (F × U))
    {oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))}
    {oF : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    (oU : _root_.Orientation ℝ U (Fin (finrank ℝ U))) {ν : F} {u : U}
    (H : ∀ (b : Basis (Fin (finrank ℝ V)) ℝ V) (c : Basis (Fin (finrank ℝ F)) ℝ F),
      c (Fin.cast h 0) = ν → (∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = L (b i)) →
        (b.orientation = oV ↔ c.orientation = oF))
    {b : Basis (Fin (finrank ℝ (V × U))) ℝ (V × U)} {c : Basis (Fin (finrank ℝ (F × U))) ℝ (F × U)}
    (h0 : c (Fin.cast h' 0) = (ν, u))
    (hc : ∀ i : Fin (finrank ℝ (V × U)), c (Fin.cast h' i.succ) = L.prodMap LinearMap.id (b i)) :
    b.orientation = oV.prod oU ↔ c.orientation = oF.prod oU := by
  have hν : ν ∉ LinearMap.range L := by
    rintro ⟨v, rfl⟩
    have hli : LinearIndependent ℝ (c ∘ Fin.cast h') :=
      c.linearIndependent.comp _ (Fin.cast_injective h')
    have hcons : c ∘ Fin.cast h' = Fin.cons (L v, u) (L.prodMap LinearMap.id ∘ b) := by
      funext i
      refine Fin.cases h0 hc i
    rw [hcons, linearIndependent_finCons, range_comp, Submodule.span_image, b.span_eq,
      Submodule.map_top] at hli
    exact hli.2 ⟨(v, u), rfl⟩
  let bV := finBasis ℝ V
  let bU := finBasis ℝ U
  obtain ⟨cF, hcF0, hcF⟩ := exists_basis_cons h hL hν bV
  let b0 := (bV.prod bU).reindex (Orientation.finSumFinrankEquiv ℝ V U)
  let c0 := (cF.prod bU).reindex (Orientation.finSumFinrankEquiv ℝ F U)
  have hc00 : c0 (Fin.cast h' 0) = (ν, 0) := by
    have : (Orientation.finSumFinrankEquiv ℝ F U).symm (Fin.cast h' 0) = Sum.inl (Fin.cast h 0) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [Orientation.finSumFinrankEquiv]
    rw [Basis.reindex_apply, this]
    simp [hcF0]
  have hc0 (i : Fin (finrank ℝ (V × U))) :
      c0 (Fin.cast h' i.succ) = L.prodMap LinearMap.id (b0 i) := by
    obtain ⟨s, rfl⟩ := (Orientation.finSumFinrankEquiv ℝ V U).surjective i
    rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rcases s with i | j
    · have : (Orientation.finSumFinrankEquiv ℝ F U).symm
          (Fin.cast h' (Orientation.finSumFinrankEquiv ℝ V U (Sum.inl i)).succ) =
            Sum.inl (Fin.cast h i.succ) := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv]
      rw [this]
      simp [hcF]
    · have : (Orientation.finSumFinrankEquiv ℝ F U).symm
          (Fin.cast h' (Orientation.finSumFinrankEquiv ℝ V U (Sum.inr j)).succ) = Sum.inr j := by
        rw [Equiv.symm_apply_eq]
        apply Fin.ext
        simp [Orientation.finSumFinrankEquiv, ← h]
        omega
      rw [this]
      simp
  have key := orientation_iff_of_cons h' (L.prodMap LinearMap.id) hc hc0 one_pos (u := (0, u))
    (by simp [h0, hc00])
  have hV := H bV cF hcF0 hcF
  have hb0 : b0.orientation = bV.orientation.prod bU.orientation :=
    (Orientation.prod_basis_orientation bV bU).symm
  have hc0' : c0.orientation = cF.orientation.prod bU.orientation :=
    (Orientation.prod_basis_orientation cF bU).symm
  have key' : b.orientation = -b0.orientation ↔ c.orientation = -c0.orientation := by
    rw [← b0.orientation_ne_iff_eq_neg, ← c0.orientation_ne_iff_eq_neg]
    exact not_congr key
  have hV' : bV.orientation ≠ -bV.orientation := Module.Ray.ne_neg_self _
  have hF' : cF.orientation ≠ -cF.orientation := Module.Ray.ne_neg_self _
  rw [hb0, hc0'] at key key'
  rcases bV.orientation_eq_or_eq_neg oV with rfl | rfl <;>
    rcases cF.orientation_eq_or_eq_neg oF with rfl | rfl <;>
    rcases bU.orientation_eq_or_eq_neg oU with rfl | rfl <;>
    simp_all [Orientation.prod_neg_left, Orientation.prod_neg_right, Orientation.neg_neg_eq]

/-- A vector of an oriented line comes first in the product of the line with an oriented space. -/
theorem orientation_inr_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = 1) (h : finrank ℝ V + 1 = finrank ℝ (F × V))
    {oF : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) {bF : Basis (Fin (finrank ℝ F)) ℝ F}
    (hbF : bF.orientation = oF) {b : Basis (Fin (finrank ℝ V)) ℝ V}
    {c : Basis (Fin (finrank ℝ (F × V))) ℝ (F × V)} {u : V}
    (h0 : c (Fin.cast h 0) = (bF (Fin.cast hF.symm 0), u))
    (hc : ∀ i : Fin (finrank ℝ V), c (Fin.cast h i.succ) = LinearMap.inr ℝ F V (b i)) :
    b.orientation = oV ↔ c.orientation = oF.prod oV := by
  let c' := (bF.prod b).reindex (Orientation.finSumFinrankEquiv ℝ F V)
  have hc'0 : c' (Fin.cast h 0) = (bF (Fin.cast hF.symm 0), 0) := by
    have : (Orientation.finSumFinrankEquiv ℝ F V).symm (Fin.cast h 0) =
        Sum.inl (Fin.cast hF.symm 0) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [Orientation.finSumFinrankEquiv]
    rw [Basis.reindex_apply, this]
    simp
  have hc' (i : Fin (finrank ℝ V)) : c' (Fin.cast h i.succ) = LinearMap.inr ℝ F V (b i) := by
    have : (Orientation.finSumFinrankEquiv ℝ F V).symm (Fin.cast h i.succ) = Sum.inr i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [Orientation.finSumFinrankEquiv, hF]
      omega
    rw [Basis.reindex_apply, this]
    simp
  have key : c.orientation = oF.prod b.orientation := by
    rw [← hbF, Orientation.prod_basis_orientation]
    exact (orientation_iff_of_cons h (LinearMap.inr ℝ F V) hc hc' one_pos (u := u)
      (by simp [h0, hc'0])).1 rfl
  rw [key]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  by_contra hb
  rw [(b.orientation_ne_iff_eq_neg _).1 (Ne.symm hb), Orientation.prod_neg_right] at h
  exact Module.Ray.ne_neg_self _ h

end LinearAlgebra

section Maps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {W : Type*} [TopologicalSpace W] [ChartedSpace H' W]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace H₁ W₁]

/-- Reversing both orientations gives an oriented face again. -/
theorem neg [IsManifold J 1 W]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW) :
    IsOrientedFace I (fun x ↦ -oN x) A j (-oW) := by
  obtain ⟨hj, hb, hinj, hd, hor⟩ := h
  refine ⟨hj, hb, hinj, hd, fun x hx b c hν hc ↦ ?_⟩
  exact (orientation_eq_neg_iff b _).trans
    ((not_congr (hor x hx b c hν hc)).trans (orientation_eq_neg_iff c _).symm)

/-- Whether a part of a manifold is an oriented face depends on the map on this part only. -/
theorem congr [IsManifold J 1 W]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j j' : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW)
    (hj : EqOn j' j A) : IsOrientedFace I oN A j' oW := by
  obtain ⟨h1, h2, h3, hd, h4⟩ := h
  have hm (x) (hx : x ∈ A) : (mfderivWithin I J j' A x : E →L[ℝ] E') = mfderivWithin I J j A x :=
    mfderivWithin_congr hj (hj hx)
  have key (x) (hx : x ∈ A) (y : W) (hy : y = j x) (b : Basis (Fin (finrank ℝ E)) ℝ E)
      (c : Basis (Fin (finrank ℝ E')) ℝ E') (hc : IsOutwardPointing J y (c (Fin.cast hd 0)))
      (hc' : ∀ i : Fin (finrank ℝ E), c (Fin.cast hd i.succ) =
        (mfderivWithin I J j A x : E →L[ℝ] E') (b i)) :
      b.orientation = oN x ↔ c.orientation = oW.toFun y := by
    subst hy
    exact h4 x hx b c hc hc'
  refine ⟨h1.congr hj, h2.congr hj.symm, fun x hx ↦ ?_, hd, fun x hx b c hν hc ↦
    key x hx _ (hj hx) b c hν fun i ↦ ?_⟩
  · have h3 := h3 x hx
    exact (hm x hx) ▸ h3
  · exact (hc i).trans (DFunLike.congr_fun (hm x hx) (b i))

/-- An open part of an oriented face is an oriented face. -/
theorem mono [IsManifold J 1 W]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A A' : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW) (hA : A' ⊆ A)
    (hA' : IsOpen A') : IsOrientedFace I oN A' j oW := by
  obtain ⟨h1, h2, h3, hd, h4⟩ := h
  have hm (x) (hx : x ∈ A') : mfderivWithin I J j A' x = mfderivWithin I J j A x := by
    rw [mfderivWithin_of_mem_nhds (hA'.mem_nhds hx),
      mfderivWithin_of_mem_nhds (Filter.mem_of_superset (hA'.mem_nhds hx) hA)]
  exact ⟨h1.mono hA, h2.mono_left hA, fun x hx ↦ hm x hx ▸ h3 x (hA hx), hd,
    fun x hx b c hν hc ↦ h4 x (hA hx) b c hν fun i ↦ hm x hx ▸ hc i⟩

/-- A diffeomorphism carries the outward vectors, and no others, to outward vectors. -/
theorem isOutwardPointing_mfderiv_iff [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁]
    [IsManifold J 1 W] [IsManifold J₁ 1 W₁] (φ : W ≃ₘ^∞⟮J, J₁⟯ W₁) {q : W} {ν : TangentSpace J q} :
    IsOutwardPointing J₁ (φ q) (mfderiv J J₁ φ q ν) ↔ IsOutwardPointing J q ν := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hb (q : W) : J₁.IsBoundaryPoint (φ q) ↔ J.IsBoundaryPoint q :=
    ((φ.isLocalDiffeomorph q).isBoundaryPoint_iff hn).symm
  constructor
  · intro h
    have h1 := h.map_mfderiv (φ.symm.mdifferentiable hn (φ q))
      (φ.symm.mfderivToContinuousLinearEquiv hn (x := φ q)).bijective
      (by rw [φ.symm_apply_apply]; exact (hb q).1 h.1)
    have h2 : (mfderiv J₁ J φ.symm (φ q) (mfderiv J J₁ φ q ν) : E') = ν := by
      have h3 := mfderiv_comp q (φ.symm.mdifferentiable hn (φ q)) (φ.mdifferentiable hn q)
      rw [show φ.symm ∘ φ = id from funext φ.symm_apply_apply, mfderiv_id] at h3
      exact (DFunLike.congr_fun h3 ν).symm
    have h4 (p p' : W) (v v' : E') (hp : p = p') (hv : v = v') (h : IsOutwardPointing J p v) :
        IsOutwardPointing J p' v' := by
      subst hp hv
      exact h
    exact h4 _ _ _ _ (φ.symm_apply_apply q) h2 h1
  · intro h
    exact h.map_mfderiv (φ.mdifferentiable hn q)
      (φ.mfderivToContinuousLinearEquiv hn (x := q)).bijective ((hb q).2 h.1)

/-- An oriented face followed by a diffeomorphism that preserves orientation is an oriented
face. -/
theorem diffeomorph_comp [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁]
    [IsManifold J 1 W] [IsManifold J₁ 1 W₁]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} {oW₁ : Manifold.Orientation J₁ W₁}
    (h : IsOrientedFace I oN A j oW) (hA : UniqueMDiffOn I A) (hdim : finrank ℝ E' = finrank ℝ E₁)
    (φ : W ≃ₘ^∞⟮J, J₁⟯ W₁) (hφ : oW.Preserves oW₁ φ) : IsOrientedFace I oN A (φ ∘ j) oW₁ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hj, hb, hinj, hd, hor⟩ := h
  have hchain {x : N} (hx : x ∈ A) : mfderivWithin I J₁ (φ ∘ j) A x =
      (mfderiv J J₁ φ (j x)).comp (mfderivWithin I J j A x) :=
    mfderiv_comp_mfderivWithin x (φ.mdifferentiable hn _)
      ((hj x hx).mdifferentiableWithinAt hn) (hA x hx)
  refine ⟨φ.contMDiff.comp_contMDiffOn hj, fun x hx ↦ ?_, fun x hx ↦ ?_, hd.trans hdim,
    fun x hx b c hc0 hci ↦ ?_⟩
  · rw [← φ.image_boundary hn]
    exact mem_image_of_mem _ (hb hx)
  · rw [hchain hx]
    exact (φ.mfderivToContinuousLinearEquiv hn (x := j x)).injective.comp (hinj x hx)
  · obtain ⟨B, hB, hBo⟩ := hφ (j x)
    let c' : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J (j x)) :=
      (c.map B.symm).reindex (finCongr hdim.symm)
    have hc' (i) : B (c' (Fin.cast hd i)) = c (Fin.cast (hd.trans hdim) i) := by
      simp only [c', Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
      rfl
    refine (hor x hx b c' ?_ fun i ↦ ?_).trans ?_
    · rw [← isOutwardPointing_mfderiv_iff φ, ← hB, hc']
      exact hc0
    · refine B.injective ?_
      rw [hc', hci, hchain hx, hB]
      rfl
    · exact (orientation_map_symm_iff hdim B c _).trans (Eq.congr_right hBo)

/-- An oriented face preceded by a map that preserves orientation is an oriented face. -/
theorem comp {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂]
    [ChartedSpace H₂ N₂] [IsManifold J 1 W]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW)
    {oN₂ : ∀ x : N₂, _root_.Orientation ℝ (TangentSpace I₂ x) (Fin (finrank ℝ E₂))} {A₂ : Set N₂}
    {ψ : N₂ → N} (hψ : ContMDiffOn I₂ I ∞ ψ A₂) (hA : UniqueMDiffOn I₂ A₂) (hm : MapsTo ψ A₂ A)
    (hdim : finrank ℝ E₂ = finrank ℝ E)
    (ho : ∀ x ∈ A₂, ∃ B : TangentSpace I₂ x ≃ₗ[ℝ] TangentSpace I (ψ x),
      (∀ v, B v = mfderivWithin I₂ I ψ A₂ x v) ∧
        _root_.Orientation.reindex ℝ (TangentSpace I (ψ x)) (finCongr hdim)
          (_root_.Orientation.map (Fin (finrank ℝ E₂)) B (oN₂ x)) = oN (ψ x)) :
    IsOrientedFace I₂ oN₂ A₂ (j ∘ ψ) oW := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hj, hb, hinj, hd, hor⟩ := h
  have hchain {x : N₂} (hx : x ∈ A₂) : mfderivWithin I₂ J (j ∘ ψ) A₂ x =
      (mfderivWithin I J j A (ψ x)).comp (mfderivWithin I₂ I ψ A₂ x) :=
    mfderivWithin_comp x ((hj _ (hm hx)).mdifferentiableWithinAt hn)
      ((hψ x hx).mdifferentiableWithinAt hn) hm (hA x hx)
  refine ⟨hj.comp hψ hm, fun x hx ↦ hb (hm hx), fun x hx ↦ ?_, (congrArg (· + 1) hdim).trans hd,
    fun x hx b c hc0 hci ↦ ?_⟩
  · obtain ⟨B, hB, -⟩ := ho x hx
    rw [hchain hx]
    exact (hinj _ (hm hx)).comp fun v w hvw ↦
      B.injective ((hB v).trans (hvw.trans (hB w).symm))
  · obtain ⟨B, hB, hBo⟩ := ho x hx
    let b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (ψ x)) :=
      (b.map B).reindex (finCongr hdim)
    refine Iff.trans ?_ (hor (ψ x) (hm hx) b' c hc0 fun i ↦ ?_)
    · exact (orientation_map_iff hdim B b (oN₂ x)).symm.trans (Eq.congr_right hBo)
    · have hi := hci (Fin.cast hdim.symm i)
      rw [hchain hx] at hi
      refine Eq.trans ?_ (hi.trans ?_)
      · rfl
      · simp only [b', Basis.reindex_apply, Basis.map_apply, hB]
        rfl

/-- An oriented face preceded by a diffeomorphism that preserves orientation is an oriented face. -/
theorem comp_diffeomorph {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂]
    [ChartedSpace H₂ N₂] [IsManifold J 1 W] [IsManifold I 1 N] [IsManifold I₂ 1 N₂]
    {oN : Manifold.Orientation I N} {oN₂ : Manifold.Orientation I₂ N₂} {j : N → W}
    {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN.toFun univ j oW)
    (hdim : finrank ℝ E₂ = finrank ℝ E) (ψ : N₂ ≃ₘ^∞⟮I₂, I⟯ N) (hψ : oN₂.Preserves oN ψ) :
    IsOrientedFace I₂ oN₂.toFun univ (j ∘ ψ) oW := by
  refine comp h ψ.contMDiff.contMDiffOn uniqueMDiffOn_univ (mapsTo_univ _ _) hdim fun x _ ↦ ?_
  obtain ⟨B, hB, hBo⟩ := hψ x
  exact ⟨B, fun v ↦ by rw [mfderivWithin_univ, hB], hBo⟩

/-- A vector that points out of a product at a boundary point of the first factor points out of
the first factor. -/
theorem isOutwardPointing_fst [IsManifold J 1 W] [IsManifold J₁ 1 W₁] {q : W × W₁}
    {ν : TangentSpace (J.prod J₁) q} (hq : J.IsBoundaryPoint q.1)
    (h : IsOutwardPointing (J.prod J₁) q ν) : IsOutwardPointing J q.1 (ν : E' × E₁).1 := by
  obtain ⟨-, ε, hε, hi⟩ := h
  refine ⟨hq, ε, hε, fun t h0 h1 ↦ ?_⟩
  have := hi t h0 h1
  rw [modelWithCorners_prod_coe, range_prodMap, interior_prod_eq, extChartAt_prod] at this
  exact this.1

/-- The product of an oriented face with an oriented manifold is an oriented face of the product. -/
theorem prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁]
    [IsManifold J 1 W] [IsManifold J₁ 1 W₁]
    {oN : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))} {A : Set N}
    {j : N → W} {oW : Manifold.Orientation J W} (h : IsOrientedFace I oN A j oW)
    (hA : UniqueMDiffOn I A) (oM : Manifold.Orientation J₁ W₁) :
    IsOrientedFace (I.prod J₁) (fun p : N × W₁ ↦
      _root_.Orientation.prod (R := ℝ) (E := E) (F := E₁) (oN p.1) (oM.toFun p.2)) (A ×ˢ univ)
        (Prod.map j id) (oW.prod oM) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨hj, hb, hinj, hd, hor⟩ := h
  have hd' : finrank ℝ (E × E₁) + 1 = finrank ℝ (E' × E₁) := by
    rw [finrank_prod, finrank_prod, ← hd]
    omega
  have hD {p : N × W₁} (hp : p ∈ A ×ˢ univ) :
      mfderivWithin (I.prod J₁) (J.prod J₁) (Prod.map j id) (A ×ˢ univ) p =
        (mfderivWithin I J j A p.1 : E →L[ℝ] E').prodMap (ContinuousLinearMap.id ℝ E₁) := by
    rw [mfderivWithin_prodMap ((hj _ hp.1).mdifferentiableWithinAt hn) mdifferentiableWithinAt_id
      (hA _ hp.1) (uniqueMDiffWithinAt_univ _), mfderivWithin_id (uniqueMDiffWithinAt_univ _)]
    rfl
  refine ⟨hj.prodMap contMDiffOn_id, fun p hp ↦ ?_, fun p hp ↦ ?_, hd', fun p hp b c hc0 hci ↦ ?_⟩
  · rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨hb hp.1, mem_univ _⟩
  · rw [hD hp]
    exact (hinj _ hp.1).prodMap injective_id
  · let w : E' × E₁ := c (Fin.cast hd' 0)
    have h1 : IsOutwardPointing J (j p.1) w.1 :=
      isOutwardPointing_fst (J₁ := J₁) (q := Prod.map j id p) (ν := w) (hb hp.1) hc0
    let b₁ : Basis (Fin (finrank ℝ (E × E₁))) ℝ (E × E₁) := b
    let c₁ : Basis (Fin (finrank ℝ (E' × E₁))) ℝ (E' × E₁) := c
    let L : E →L[ℝ] E' := mfderivWithin I J j A p.1
    have hL : Injective L := hinj _ hp.1
    have key := orientation_prod_iff (L := L.toLinearMap) hL hd hd' (oV := oN p.1)
      (oF := oW.toFun (j p.1)) (oM.toFun p.2) (ν := w.1) (u := w.2) (b := b₁) (c := c₁)
      (fun b' c' hc0' hci' ↦ hor _ hp.1 b' c'
        ((congrArg (fun v : E' ↦ IsOutwardPointing J (j p.1) v) hc0').mpr h1) hci') rfl
    refine key fun i ↦ (hci i).trans ?_
    rw [hD hp]
    rfl

/-- The product of an oriented manifold with an end point of an oriented curve, at which the
direction out of the curve is positive, is an oriented face of the product with the curve. -/
theorem prodMk_left [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₁] [IsManifold J 1 W]
    [IsManifold J₁ 1 W₁] (hW : finrank ℝ E' = 1) {t : W} (ht : J.IsBoundaryPoint t)
    {oW : Manifold.Orientation J W}
    (ho : ∀ b : Basis (Fin (finrank ℝ E')) ℝ (TangentSpace J t),
      IsOutwardPointing J t (b (Fin.cast hW.symm 0)) → b.orientation = oW.toFun t)
    (oM : Manifold.Orientation J₁ W₁) :
    IsOrientedFace J₁ oM.toFun univ (fun x ↦ (t, x)) (oW.prod oM) := by
  have hd : finrank ℝ E₁ + 1 = finrank ℝ (E' × E₁) := by
    rw [finrank_prod, hW, add_comm]
  have hD (x : W₁) : mfderivWithin J₁ (J.prod J₁) (fun x ↦ (t, x)) univ x =
      ContinuousLinearMap.inr ℝ E' E₁ := by
    rw [mfderivWithin_univ]
    exact mfderiv_prod_right
  refine ⟨contMDiffOn_const.prodMk contMDiffOn_id, fun x _ ↦ ?_, fun x _ ↦ ?_, hd,
    fun x _ b c hc0 hci ↦ ?_⟩
  · rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨ht, mem_univ _⟩
  · rw [hD]
    exact fun v w hvw ↦ congrArg Prod.snd hvw
  · let w : E' × E₁ := c (Fin.cast hd 0)
    have h1 : IsOutwardPointing J t w.1 :=
      isOutwardPointing_fst (J₁ := J₁) (q := (t, x)) (ν := w) ht hc0
    have hw : w.1 ≠ 0 := by
      obtain ⟨hb, ε, hε, h⟩ := h1
      intro h0
      refine (ModelWithCorners.isBoundaryPoint_iff.1 hb).2 ?_
      simpa [h0] using h (ε / 2) (by positivity) (by linarith)
    obtain ⟨bF, hbF⟩ : ∃ bF : Basis (Fin (finrank ℝ E')) ℝ E', bF (Fin.cast hW.symm 0) = w.1 :=
      ⟨(FiniteDimensional.basisSingleton (Fin 1) hW w.1 hw).reindex (finCongr hW.symm), by simp⟩
    let b₁ : Basis (Fin (finrank ℝ E₁)) ℝ E₁ := b
    let c₁ : Basis (Fin (finrank ℝ (E' × E₁))) ℝ (E' × E₁) := c
    have hbo := ho bF ((congrArg (fun v : E' ↦ IsOutwardPointing J t v) hbF).mpr h1)
    refine orientation_inr_iff hW hd (oM.toFun x) (b := b₁) (c := c₁) (u := w.2) hbo
      (Prod.ext hbF.symm rfl) fun i ↦ (hci i).trans ?_
    rw [hD]
    rfl

end Maps

end ComplementaryLemmas.OrientedFace
