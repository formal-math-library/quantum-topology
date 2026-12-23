import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Product

/-!
# Products of shifts of orthogonal spectra

A bimorphism of orthogonal spectra from `X` and `Y` to `Z` gives a bimorphism from the shifts of `X`
by `V` and of `Y` by `W` to the shift of `Z` by `V ⊕ W`, natural in `V` and `W` and in the spectra.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum Topology
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {V V' W W' : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
variable (V W) in
/-- The isometry `(ℝⁿ ⊕ V) ⊕ (ℝᵐ ⊕ W) → ℝᵏ ⊕ (V ⊕ W)`, `n + m = k`. -/
def shiftShuffle {n m k : ℕ} (h : n + m = k) :
    WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin n) × V) ×
      WithLp 2 (EuclideanSpace ℝ (Fin m) × W)) →ₗᵢ[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin k) × WithLp 2 (V × W)) :=
  LinearMap.isometryOfInner
    { toFun x := WithLp.toLp 2 (pair h x.fst.fst.ofLp x.snd.fst.ofLp,
        WithLp.toLp 2 (x.fst.snd, x.snd.snd))
      map_add' _ _ := congrArg (WithLp.toLp 2) (Prod.ext (pair_add h _ _ _ _).symm rfl)
      map_smul' _ _ := congrArg (WithLp.toLp 2) (Prod.ext (smul_pair h _ _ _).symm rfl) }
    fun x y => by
      have e (n : ℕ) (a b : EuclideanSpace ℝ (Fin n)) : ⟪a, b⟫ = a.ofLp ⬝ᵥ b.ofLp :=
        (EuclideanSpace.inner_eq_star_dotProduct a b).trans (dotProduct_comm _ _)
      change ⟪WithLp.toLp 2 (pair h x.fst.fst.ofLp x.snd.fst.ofLp, WithLp.toLp 2 _),
        WithLp.toLp 2 (pair h y.fst.fst.ofLp y.snd.fst.ofLp, WithLp.toLp 2 _)⟫ = _
      simp only [WithLp.prod_inner_apply]
      rw [inner_pair, e, e]
      exact add_add_add_comm (G := ℝ) _ _ _ _

variable {X Y Z : OrthogonalSpectrum.{u}} (b : Bimorphism X Y Z)

variable (V W) in
/-- The product `X(ℝⁿ ⊕ V) × Y(ℝᵐ ⊕ W) → Z(ℝᵏ ⊕ (V ⊕ W))` of the levels of two shifts. -/
def shiftedPair {n m k : ℕ} (h : n + m = k)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (r : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) :
    Z.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin k) × WithLp 2 (V × W))) :=
  spaceAtMap Z (shiftShuffle V W h) 0 (spaceAtPair b q r)

/-- The product of the levels of two shifts is natural in `V` and `W`. -/
theorem shiftedPair_map {n m k : ℕ} (h : n + m = k) (φ : V →ₗᵢ[ℝ] V') (ψ : W →ₗᵢ[ℝ] W')
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (r : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) :
    shiftedPair V' W' b h (spaceAtMap X (isometrySum .id φ) 0 q)
      (spaceAtMap Y (isometrySum .id ψ) 0 r) =
      spaceAtMap Z (isometrySum .id (isometrySum φ ψ)) 0 (shiftedPair V W b h q r) := by
  rw [shiftedPair, spaceAtPair_map_zero, spaceAtMap_zero_comp, shiftedPair, spaceAtMap_zero_comp]
  rfl

theorem shiftedPair_act {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (r : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) :
    shiftedPair V W b h (shiftedAct V X A q) (shiftedAct W Y B r) =
      shiftedAct _ Z C (shiftedPair V W b h q r) := by
  rw [shiftedPair, shiftedAct, shiftedAct, spaceAtPair_map_zero, spaceAtMap_zero_comp, shiftedPair,
    shiftedAct, spaceAtMap_zero_comp]
  congr 1
  refine LinearIsometry.ext fun x => ?_
  exact congrArg (fun v => WithLp.toLp 2 (v, _)) (rotation_pair h A B C hC _ _).symm

theorem shiftedPair_base {n m k : ℕ} (h : n + m = k)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (r : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) :
    shiftedPair V W b h (X.spaceAtBase _) r = Z.spaceAtBase _ ∧
      shiftedPair V W b h q (Y.spaceAtBase _) = Z.spaceAtBase _ := by
  rw [shiftedPair, shiftedPair, spaceAtPair_base_left, spaceAtPair_base_right, spaceAtMap_base]
  exact ⟨rfl, rfl⟩

theorem pair_pair_cast {n m p q k l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin p → ℝ) :
    pair h₂ x (pair h₁ y z).ofLp = pair h₄ (pair h₃ x y).ofLp z :=
  congrArg (WithLp.toLp 2) (append_append_cast h₁ h₂ h₃ h₄ x y z)

theorem shiftedPair_σ_right {n m p q k l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (x : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (y : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) (u : OnePoint (Fin p → ℝ)) :
    shiftedPair V W b h₂ x (shiftedσ W Y h₁ y u) =
      shiftedσ _ Z h₄ (shiftedPair V W b h₃ x y) u := by
  induction u using OnePoint.rec with
  | infty =>
    exact (congrArg _ (spaceAtExtend_infty Y _ y)).trans
      ((shiftedPair_base b h₂ x (Y.spaceAtBase _)).2.trans (spaceAtExtend_infty Z _ _).symm)
  | coe w =>
    rw [shiftedσ_coe, shiftedσ_coe, shiftedPair, shiftedPair, spaceAtPair_map_right b _
      (fun v => inner_coordinateInclusion h₁ v w), spaceAtMap_comp Z _ _ (fun v => ?_)
      (fun _ => inner_zero_right _), spaceAtMap_comp Z _ _ (fun _ => inner_zero_right _)
      (fun v => inner_coordinateInclusion h₄ v w), map_zero, zero_add, add_zero]
    · congr 1
      · exact LinearIsometry.ext fun x => congrArg (fun v => WithLp.toLp 2 (v, _))
          (pair_pair_cast h₁ h₂ h₃ h₄ x.fst.fst.ofLp x.snd.fst.ofLp 0)
      · refine congrArg (fun v => WithLp.toLp 2 (v, _))
          ((pair_pair_cast h₁ h₂ h₃ h₄ 0 0 w).trans ?_)
        rw [pair_zero_zero]
        rfl
    · rw [WithLp.prod_inner_apply, inner_zero_right, zero_add]
      exact inner_coordinateInclusion h₁ v.snd w

theorem shiftedPair_σ_left {n m p q k l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin p → ℝ), C.1 *ᵥ
      (Fin.append (Fin.append x y ∘ Fin.cast h₃.symm) z ∘ Fin.cast h₄.symm) =
        Fin.append (Fin.append x z ∘ Fin.cast h₁.symm) y ∘ Fin.cast h₂.symm)
    (x : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (y : Y.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin m) × W))) (u : OnePoint (Fin p → ℝ)) :
    shiftedPair V W b h₂ (shiftedσ V X h₁ x u) y =
      shiftedAct _ Z C (shiftedσ _ Z h₄ (shiftedPair V W b h₃ x y) u) := by
  have hC' (x : Fin n → ℝ) (y : Fin m → ℝ) (z : Fin p → ℝ) :
      rotation C (pair h₄ (pair h₃ x y).ofLp z) = pair h₂ (pair h₁ x z).ofLp y :=
    congrArg (WithLp.toLp 2) (hC x y z)
  induction u using OnePoint.rec with
  | infty =>
    refine (congrArg (shiftedPair V W b h₂ · y) (spaceAtExtend_infty X _ x)).trans
      ((shiftedPair_base b h₂ (X.spaceAtBase _) y).1.trans ?_)
    exact ((congrArg _ (spaceAtExtend_infty Z _ _)).trans (spaceAtMap_base Z _ _)).symm
  | coe w =>
    rw [shiftedσ_coe, shiftedσ_coe, shiftedPair, shiftedPair, shiftedAct, spaceAtPair_map_left b _
      (fun v => inner_coordinateInclusion h₁ v w), spaceAtMap_comp Z _ _ (fun v => ?_)
      (fun _ => inner_zero_right _), spaceAtMap_comp Z _ _ (fun _ => inner_zero_right _)
      (fun v => inner_coordinateInclusion h₄ v w), spaceAtMap_comp Z _ _ (fun v => ?_)
      (fun _ => inner_zero_right _), map_zero, zero_add, add_zero, add_zero]
    · congr 1
      · exact LinearIsometry.ext fun x => congrArg (fun v => WithLp.toLp 2 (v, _))
          (hC' x.fst.fst.ofLp x.snd.fst.ofLp 0).symm
      · refine congrArg (fun v => WithLp.toLp 2 (v, _)) ((hC' 0 0 w).symm.trans ?_)
        rw [pair_zero_zero]
        rfl
    · rw [map_zero, zero_add]
      exact inner_coordinateInclusion h₄ (shiftShuffle V W h₃ v) w
    · rw [WithLp.prod_inner_apply, inner_zero_right, add_zero]
      exact inner_coordinateInclusion h₁ v.fst w

variable (V W) in
/-- The bimorphism from the shifts of `X` by `V` and of `Y` by `W` to the shift of `Z` by `V ⊕ W`
that a bimorphism from `X` and `Y` to `Z` gives. -/
def shiftedBimorphism : Bimorphism (shiftedSpectrum V X) (shiftedSpectrum W Y)
    (shiftedSpectrum (WithLp 2 (V × W)) Z) where
  map _ _ _ h := shiftedPair V W b h
  continuous_map _ _ _ h :=
    (continuous_spaceAtMap Z (shiftShuffle V W h) 0).continuousGeneratedBy.comp
      (kContinuous_spaceAtPair b)
  map_base _ _ _ h x y := shiftedPair_base b h x y
  map_equivariant _ _ _ h A B C hC x y := shiftedPair_act b h A B C hC x y
  map_σ_right _ _ _ _ _ _ h₁ h₂ h₃ h₄ x y u := shiftedPair_σ_right b h₁ h₂ h₃ h₄ x y u
  map_σ_left _ _ _ _ _ _ h₁ h₂ h₃ h₄ C hC x y u := shiftedPair_σ_left b h₁ h₂ h₃ h₄ C hC x y u

/-- The products of shifts are natural in the inner product spaces. -/
theorem shiftedBimorphism_map {n m k : ℕ} (h : n + m = k) (φ : V →ₗᵢ[ℝ] V') (ψ : W →ₗᵢ[ℝ] W')
    (x : (shiftedSpectrum V X).X n) (y : (shiftedSpectrum W Y).X m) :
    (shiftedBimorphism V' W' b).map n m k h ((shiftedMap X φ).f n x) ((shiftedMap Y ψ).f m y) =
      (shiftedMap Z (isometrySum φ ψ)).f k ((shiftedBimorphism V W b).map n m k h x y) :=
  shiftedPair_map b h φ ψ x y

/-- The products of shifts are natural in the spectra. -/
theorem shiftedBimorphism_hom {X' Y' Z' : OrthogonalSpectrum.{u}} (b' : Bimorphism X' Y' Z')
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (e : ∀ n m k i x y, h.f k (b.map n m k i x y) = b'.map n m k i (f.f n x) (g.f m y))
    {n m k : ℕ} (i : n + m = k) (x : (shiftedSpectrum V X).X n) (y : (shiftedSpectrum W Y).X m) :
    (shiftedHom (WithLp 2 (V × W)) h).f k ((shiftedBimorphism V W b).map n m k i x y) =
      (shiftedBimorphism V W b').map n m k i ((shiftedHom V f).f n x) ((shiftedHom W g).f m y) :=
  (spaceAtHom_map h (shiftShuffle V W i) 0 _).trans
    (congrArg (spaceAtMap Z' (shiftShuffle V W i) 0) (spaceAtPair_hom b b' f g h e x y))

end

end ComplementaryLemmas
