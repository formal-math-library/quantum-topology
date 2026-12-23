import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.ShiftedSpectrum

/-!
# The shift of an orthogonal spectrum by the space zero

An orthonormal basis `v` of `V` with `n` members identifies `X n` with `X(V)`. For `V = 0` the
standard bases of `ℝⁿ ⊕ V` identify an orthogonal spectrum `X` with its shift by `V`, naturally in
`X` and in `V`.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild
open scoped RealInnerProductSpace

noncomputable section

variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The point `[v, x]` of `X(V)`, for an orthonormal basis `v` of `V` with `n` members and a point
`x` of `X n`. -/
def spaceAtBasis (X : OrthogonalSpectrum.{u}) {n : ℕ} (h : n = finrank ℝ V) {v : Fin n → V}
    (hv : Orthonormal ℝ v) (x : X.X n) : X.spaceAt V :=
  spaceAtMk X (v ∘ Fin.cast h.symm) (hv.comp _ (Fin.cast_injective _)) (h ▸ x)

section Basis

variable (X : OrthogonalSpectrum.{u}) {n : ℕ} (h : n = finrank ℝ V) {v : Fin n → V}
  (hv : Orthonormal ℝ v)

theorem continuous_spaceAtBasis : Continuous (spaceAtBasis X h hv) := by
  subst h
  exact continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

theorem spaceAtBasis_base : spaceAtBasis X h hv (X.base n) = X.spaceAtBase V := by
  subst h
  exact Quot.sound (.collapse _ _ (.inr rfl) (.inl rfl))

/-- A basis changed by an orthogonal matrix gives the same points, changed by the matrix. -/
theorem spaceAtBasis_act (A : Matrix.orthogonalGroup (Fin n) ℝ) {w : Fin n → V}
    (hw : Orthonormal ℝ w) (e : w = fun j => ∑ i, A.1 i j • v i) (x : X.X n) :
    spaceAtBasis X h hv (X.act n A x) = spaceAtBasis X h hw x := by
  subst h
  exact (Quot.sound (.balance ⟨v, hv⟩ ⟨w, hw⟩ A x e)).symm

theorem spaceAtHom_basis {Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (x : X.X n) :
    spaceAtHom f (spaceAtBasis X h hv x) = spaceAtBasis Y h hv (f.f n x) := by
  subst h
  rfl

/-- The maps of isometric embeddings in terms of orthonormal bases. -/
theorem spaceAtExtend_basis {φ : V →ₗᵢ[ℝ] W} {m k : ℕ} (b : ComplementFrame φ m)
    (h' : k = finrank ℝ W) (e : n + m = k) {w : Fin k → W} (hw : Orthonormal ℝ w)
    (ew : w = Fin.append (φ ∘ v) b.b ∘ Fin.cast e.symm) (s : OnePoint (Fin m → ℝ)) (x : X.X n) :
    spaceAtExtend X b s (spaceAtBasis X h hv x) = spaceAtBasis X h' hw (X.σ n m k e x s) := by
  subst h h' ew
  rfl

theorem spaceAtMap_basis {φ : V →ₗᵢ[ℝ] W} (h' : n = finrank ℝ W) {w : Fin n → W}
    (hw : Orthonormal ℝ w) (ew : φ ∘ v = w) (x : X.X n) :
    spaceAtMap X φ 0 (spaceAtBasis X h hv x) = spaceAtBasis X h' hw x := by
  let b : ComplementFrame φ 0 :=
    { b := Fin.elim0, orthonormal := ⟨fun i => i.elim0, fun i => i.elim0⟩
      inner_eq_zero := fun _ i => i.elim0, finrank_add := h.symm.trans h' }
  have hb : b.vec 0 = 0 := Finset.sum_eq_zero fun i _ => i.elim0
  rw [← hb, ← spaceAtExtend_eq_map, spaceAtExtend_basis X h hv b h' rfl hw, X.σ_zero]
  rw [← ew]
  funext i
  exact (Fin.append_left (φ ∘ v) b.b i).symm

end Basis

section Inverse

variable (X : OrthogonalSpectrum.{u})

/-- An orthonormal basis as a frame of the complement of the space zero. -/
def basisFrame {v : Fin (finrank ℝ V) → V} (hv : Orthonormal ℝ v) :
    ComplementFrame (⊥ : Submodule ℝ V).subtypeₗᵢ (finrank ℝ V) where
  b := v
  orthonormal := hv
  inner_eq_zero w i := by rw [Subsingleton.elim w 0, map_zero, inner_zero_left]
  finrank_add := by rw [finrank_bot, zero_add]

/-- The point of `X d` with which a point `[u, x]` of `X(V)` is written in the basis `v`. -/
def basisCoordinate {v : Fin (finrank ℝ V) → V} (hv : Orthonormal ℝ v) :
    ({v : Fin (finrank ℝ V) → V // Orthonormal ℝ v} ⊕ Unit) × X.X (finrank ℝ V) →
      X.X (finrank ℝ V)
  | (.inl u, x) => X.act _ ((basisFrame hv).change (basisFrame u.2)) x
  | (.inr _, _) => X.base _

theorem continuous_basisCoordinate {v : Fin (finrank ℝ V) → V} (hv : Orthonormal ℝ v) :
    Continuous (basisCoordinate X hv) := by
  rw [← Homeomorph.sumProdDistrib.symm.comp_continuous_iff']
  refine continuous_sum_dom.2 ⟨?_, continuous_const⟩
  refine (X.continuous_act _).comp (Continuous.prodMk ?_ continuous_snd)
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  exact continuous_const.inner ((continuous_apply j).comp
    (continuous_subtype_val.comp continuous_fst))

/-- An orthonormal basis identifies `X n` with `X(V)`. -/
theorem exists_inverse_spaceAtBasis {n : ℕ} (h : n = finrank ℝ V) {v : Fin n → V}
    (hv : Orthonormal ℝ v) : ∃ g : X.spaceAt V → X.X n, Continuous g ∧
      (∀ x, g (spaceAtBasis X h hv x) = x) ∧ ∀ q, spaceAtBasis X h hv (g q) = q := by
  subst h
  refine ⟨Quot.lift (basisCoordinate X hv) ?_, continuous_quot_lift _
    (continuous_basisCoordinate X hv), fun x => ?_, fun q => ?_⟩
  · rintro _ _ (⟨⟨p, x⟩, ⟨q, y⟩, hp, hq⟩ | ⟨u, w, A, x, e⟩)
    · have (p) (hp : p.1 = .inr () ∨ p.2 = X.base (finrank ℝ V)) :
          basisCoordinate X hv p = X.base _ := by
        rcases p with ⟨u | u, x⟩
        · obtain rfl : x = X.base _ := hp.resolve_left Sum.inl_ne_inr
          exact X.act_base _ _
        · rfl
      rw [this _ hp, this _ hq]
    · change X.act _ _ x = X.act _ _ (X.act _ A x)
      rw [← X.act_mul]
      congr 1
      ext i j
      change ⟪v i, w.1 j⟫ = ∑ k, ⟪v i, u.1 k⟫ * A.1 k j
      rw [e, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, mul_comm]
  · change X.act _ _ x = x
    convert X.act_one _ x
    ext i j
    exact (orthonormal_iff_ite.1 hv i j).trans (Matrix.one_apply).symm
  · obtain ⟨⟨u | u, x⟩, rfl⟩ := Quot.exists_rep q
    · exact spaceAtBasis_act X rfl hv _ u.2 ((basisFrame hv).eq_sum_change (basisFrame u.2)) x
    · exact Quot.sound (.collapse _ _ (.inr rfl) (.inl rfl))

end Inverse

/-- A map of orthogonal spectra that has a continuous inverse on each level is an isomorphism. -/
theorem isIso_of_inverse {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y)
    (h : ∀ n, ∃ g : Y.X n → X.X n, Continuous g ∧ (∀ x, g (f.f n x) = x) ∧ ∀ y, f.f n (g y) = y) :
    IsIso f := by
  choose g hg hl hr using h
  refine ⟨⟨g, hg, fun n => ?_, fun n A y => ?_, fun n m k h y s => ?_⟩,
    spectrumHom_ext hl, spectrumHom_ext hr⟩
  · rw [← f.f_base, hl]
  · rw [← hr n y, ← f.f_act, hl, hl]
  · rw [← hr n y, ← f.f_σ, hl, hl]

section Zero

variable [Subsingleton V] [Subsingleton W] {n : ℕ}

variable (V n) in
/-- The standard basis of `ℝⁿ ⊕ V` for `V = 0`. -/
def zeroBasis (i : Fin n) : WithLp 2 (EuclideanSpace ℝ (Fin n) × V) :=
  WithLp.toLp 2 (EuclideanSpace.single i 1, 0)

variable (V n) in
omit [FiniteDimensional ℝ V] [Subsingleton V] in
theorem orthonormal_zeroBasis : Orthonormal ℝ (zeroBasis V n) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← orthonormal_iff_ite.1 (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)) i j]
  rw [zeroBasis, zeroBasis, WithLp.prod_inner_apply, inner_zero_right, add_zero]

variable (V n) in
theorem finrank_sum_zero : n = finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) := by
  rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × V)).finrank_eq, finrank_prod,
    finrank_euclideanSpace_fin, finrank_zero_of_subsingleton, add_zero]

omit [FiniteDimensional ℝ V] [Subsingleton V] in
theorem rotation_zeroBasis (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    isometrySum (rotation A) .id ∘ zeroBasis V n = fun j => ∑ i, A.1 i j • zeroBasis V n i := by
  funext j
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin n) × V) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × V)).symm.toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _
  change L (rotation A (EuclideanSpace.single j 1)) = ∑ i, A.1 i j • L (EuclideanSpace.single i 1)
  simp only [← map_smul, ← map_sum]
  congr 1
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  simp [rotation, Pi.single_apply]

theorem single_castAdd (m : ℕ) (i : Fin n) : EuclideanSpace.single (Fin.castAdd m i) (1 : ℝ) =
    pair rfl (EuclideanSpace.single i (1 : ℝ)).ofLp 0 := by
  refine WithLp.ofLp_injective 2 (funext fun j => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [pair, Pi.single_apply]
  · simp [pair, Fin.ext_iff]
    omega

theorem single_natAdd {m : ℕ} (i : Fin m) : EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ) =
    pair rfl 0 (Pi.single i 1) := by
  refine WithLp.ofLp_injective 2 (funext fun j => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [pair, Fin.ext_iff]
    omega
  · simp [pair, Pi.single_apply]

omit [Subsingleton V] in
theorem append_zeroBasis {m k : ℕ} (h : n + m = k) :
    zeroBasis V k = Fin.append (isometrySum (coordinateInclusion h) .id ∘ zeroBasis V n)
      (coordinateFrame V h).b ∘ Fin.cast h.symm := by
  subst h
  funext i
  rw [Function.comp_apply, Fin.cast_eq_self]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    exact congrArg (fun v => WithLp.toLp 2 (v, (0 : V))) (single_castAdd m i)
  · rw [Fin.append_right]
    exact congrArg (fun v => WithLp.toLp 2 (v, (0 : V))) (single_natAdd i)

variable (V) in
/-- For `V = 0` the spectrum `X` is its shift by `V`: a point `x` of `X n` goes to the point
`[e, x]` of `X(ℝⁿ ⊕ V)`, for the standard basis `e`. -/
def zeroShift (X : OrthogonalSpectrum.{u}) : X ⟶ shiftedSpectrum V X where
  f n := spaceAtBasis X (finrank_sum_zero V n) (orthonormal_zeroBasis V n)
  continuous_f _ := continuous_spaceAtBasis X _ _
  f_base _ := spaceAtBasis_base X _ _
  f_act n A x := (spaceAtBasis_act X _ _ A
    ((orthonormal_zeroBasis V n).comp_linearIsometry (isometrySum (rotation A) .id))
    (rotation_zeroBasis A) x).trans
      (spaceAtMap_basis X _ (orthonormal_zeroBasis V n) _ _ rfl x).symm
  f_σ n _ k h x s := (spaceAtExtend_basis X (finrank_sum_zero V n) (orthonormal_zeroBasis V n)
    (coordinateFrame V h) (finrank_sum_zero V k) h (orthonormal_zeroBasis V k)
    (append_zeroBasis h) s x).symm

theorem zeroShift_hom {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) :
    f ≫ zeroShift V Y = zeroShift V X ≫ shiftedHom V f :=
  spectrumHom_ext fun n x =>
    (spaceAtHom_basis X (finrank_sum_zero V n) (orthonormal_zeroBasis V n) f x).symm

theorem zeroShift_map (X : OrthogonalSpectrum.{u}) (φ : V →ₗᵢ[ℝ] W) :
    zeroShift V X ≫ shiftedMap X φ = zeroShift W X :=
  spectrumHom_ext fun n x => spaceAtMap_basis X (φ := isometrySum .id φ) (finrank_sum_zero V n)
    (orthonormal_zeroBasis V n) (finrank_sum_zero W n) (orthonormal_zeroBasis W n) (funext fun i =>
      congrArg (fun w => WithLp.toLp 2 (EuclideanSpace.single i (1 : ℝ), w)) (map_zero φ)) x

instance isIso_zeroShift (X : OrthogonalSpectrum.{u}) : IsIso (zeroShift V X) :=
  isIso_of_inverse _ fun n =>
    exists_inverse_spaceAtBasis X (finrank_sum_zero V n) (orthonormal_zeroBasis V n)

end Zero

end

end ComplementaryLemmas
