import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.ComplementaryLemmas.ShiftedSpectrum.Zero

/-!
# Geometric fixed points and isomorphisms of groups

The geometric fixed points of an orthogonal spectrum with an action of a finite group depend on an
enumeration of the group. An isomorphism `e : G ≃* K` permutes the coordinates of the regular
representations, so that the fixed points under `K` are those under `G` of the restricted action.
Therefore genuine equivalences are preserved and detected by restriction along isomorphisms.
-/

open CategoryTheory Matrix Topology OrthogonalSpectrum

universe u v w

noncomputable section

namespace ComplementaryLemmas.GenuineTransport

variable {X Y : OrthogonalSpectrum.{u}} {a b c : ℕ}

/-- The matrix that permutes the coordinates. -/
def permute (s : Equiv.Perm (Fin a)) : Matrix.orthogonalGroup (Fin a) ℝ :=
  ⟨(s⁻¹).permMatrix ℝ, (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one])⟩

theorem eq_of_equiv (s : Fin a ≃ Fin b) : a = b := by simpa using Fintype.card_congr s

/-- The map of levels that renames the coordinates. -/
def relabel (X : OrthogonalSpectrum.{u}) (s : Fin a ≃ Fin b) (x : X.X a) : X.X b :=
  X.act b (permute ((finCongr (eq_of_equiv s).symm).trans s))
    (X.σ a 0 b (eq_of_equiv s) x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))

theorem relabel_perm (s : Equiv.Perm (Fin a)) (x : X.X a) :
    relabel X s x = X.act a (permute s) x := by
  rw [relabel, X.σ_zero]
  rfl

theorem permute_one : permute (1 : Equiv.Perm (Fin a)) = 1 := by
  refine Subtype.ext ?_
  change (1⁻¹ : Equiv.Perm (Fin a)).permMatrix ℝ = 1
  rw [inv_one, Matrix.permMatrix_one]

theorem permute_mul (s t : Equiv.Perm (Fin a)) : permute (s * t) = permute s * permute t := by
  refine Subtype.ext ?_
  change ((s * t)⁻¹).permMatrix ℝ = (s⁻¹).permMatrix ℝ * (t⁻¹).permMatrix ℝ
  rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]

theorem relabel_relabel (s : Fin a ≃ Fin b) (t : Fin b ≃ Fin c) (x : X.X a) :
    relabel X t (relabel X s x) = relabel X (s.trans t) x := by
  obtain rfl := eq_of_equiv s
  obtain rfl := eq_of_equiv t
  rw [relabel_perm, relabel_perm, relabel_perm, ← X.act_mul, ← permute_mul]
  rfl

theorem relabel_refl (x : X.X a) : relabel X (Equiv.refl _) x = x := by
  rw [relabel_perm]
  exact (congrArg (X.act a · x) permute_one).trans (X.act_one a x)

theorem continuous_relabel (s : Fin a ≃ Fin b) : Continuous (relabel X s) :=
  (X.continuous_act b).comp (continuous_const.prodMk
    ((X.continuous_σ a 0 b (eq_of_equiv s)).comp (continuous_id.prodMk continuous_const)))

theorem map_relabel (f : X ⟶ Y) (s : Fin a ≃ Fin b) (x : X.X a) :
    f.f b (relabel X s x) = relabel Y s (f.f a x) := by
  rw [relabel, f.f_act, f.f_σ]
  rfl

theorem relabel_base (s : Fin a ≃ Fin b) : relabel X s (X.base a) = X.base b := by
  rw [relabel, X.σ_base, X.act_base]

theorem relabel_act (s : Fin a ≃ Fin b) {A : Matrix.orthogonalGroup (Fin a) ℝ}
    {B : Matrix.orthogonalGroup (Fin b) ℝ} (hB : B.1 = Matrix.reindex s s A.1) (x : X.X a) :
    relabel X s (X.act a A x) = X.act b B (relabel X s x) := by
  obtain rfl := eq_of_equiv s
  rw [relabel_perm, relabel_perm, ← X.act_mul, ← X.act_mul]
  congr 1
  refine Subtype.ext ?_
  change s.symm.toPEquiv.toMatrix * A.1 = B.1 * s.symm.toPEquiv.toMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, hB]
  ext i j
  exact congrArg (A.1 (s.symm i)) (s.symm_apply_apply j).symm

theorem relabel_σ {n m k n' m' k' : ℕ} (h : n + m = k) (h' : n' + m' = k') (s : Fin n ≃ Fin n')
    (t : Fin m ≃ Fin m') (r : Fin k ≃ Fin k')
    (hs : ∀ i, r (Fin.cast h (Fin.castAdd m i)) = Fin.cast h' (Fin.castAdd m' (s i)))
    (ht : ∀ i, r (Fin.cast h (Fin.natAdd n i)) = Fin.cast h' (Fin.natAdd n' (t i)))
    (x : X.X n) (v : OnePoint (Fin m → ℝ)) :
    relabel X r (X.σ n m k h x v) =
      X.σ n' m' k' h' (relabel X s x) (OnePoint.map (fun v => v ∘ t.symm) v) := by
  obtain rfl := eq_of_equiv s
  obtain rfl := eq_of_equiv t
  obtain rfl := eq_of_equiv r
  rw [relabel_perm, relabel_perm]
  have hC : (permute r).1 = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks (permute s).1 0 0 (permute t).1) := by
    refine RegularRep.permMatrix_eq_reindex_fromBlocks _ _ _ _ (fun i => ?_) fun i => ?_
    · refine r.symm_apply_eq.2 ((hs _).trans ?_).symm
      exact congrArg (fun i => Fin.cast h (Fin.castAdd m i)) (s.apply_symm_apply i)
    · refine r.symm_apply_eq.2 ((ht _).trans ?_).symm
      exact congrArg (fun i => Fin.cast h (Fin.natAdd n i)) (t.apply_symm_apply i)
  rw [← X.σ_equivariant n m k h (permute s) (permute t) (permute r) hC x v]
  congr 1
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (Matrix.permMatrix_mulVec (t⁻¹ : Equiv.Perm (Fin m)))

/-! ### The regular representations of isomorphic groups -/

variable {G : Type v} {K : Type w} [Group G] [Group K] [Finite G] [Finite K] (e : G ≃* K)

/-- The isomorphism `ℝⁿ ⊗ ρ_G ≅ ℝⁿ ⊗ ρ_K`, as a bijection of the coordinates. -/
def regularEquiv (n : ℕ) : Fin (n * Nat.card G) ≃ Fin (n * Nat.card K) :=
  (regularIndex G n).symm.trans (((Equiv.refl _).prodCongr e.toEquiv).trans (regularIndex K n))

theorem regularEquiv_regularPerm (n : ℕ) (g : G) (i : Fin (n * Nat.card G)) :
    regularEquiv e n (regularPerm G n g i) = regularPerm K n (e g) (regularEquiv e n i) := by
  simp only [regularEquiv, regularPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact congrArg _ (Prod.ext rfl (by simp))

theorem regularMatrix_eq (n : ℕ) (g : G) : (regularMatrix K n (e g)).1 =
    Matrix.reindex (regularEquiv e n) (regularEquiv e n) (regularMatrix G n g).1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (regularEquiv e n).surjective i
  obtain ⟨j, rfl⟩ := (regularEquiv e n).surjective j
  simp [regularMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, ← regularEquiv_regularPerm]

theorem divNat_regularEquiv (n : ℕ) (i : Fin (n * Nat.card G)) :
    (regularEquiv e n i).divNat = i.divNat := by
  simp [regularEquiv, regularIndex, RegularRep.divNat_finProdFinEquiv]

theorem modNat_regularEquiv (n : ℕ) (i : Fin (n * Nat.card G)) : (regularEquiv e n i).modNat =
    Finite.equivFin K (e ((Finite.equivFin G).symm i.modNat)) := by
  simp [regularEquiv, regularIndex, RegularRep.modNat_finProdFinEquiv]

theorem tensorOne_eq (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) : (tensorOne K n A).1 =
    Matrix.reindex (regularEquiv e n) (regularEquiv e n) (tensorOne G n A).1 := by
  ext i j
  obtain ⟨i, rfl⟩ := (regularEquiv e n).surjective i
  obtain ⟨j, rfl⟩ := (regularEquiv e n).surjective j
  simp [RegularRep.tensorOne_apply, divNat_regularEquiv, modNat_regularEquiv, Matrix.one_apply]

theorem regularDiagonal_eq (m : ℕ) (v : Fin m → ℝ) :
    regularDiagonal G m v ∘ (regularEquiv e m).symm = regularDiagonal K m v := by
  funext j
  obtain ⟨j, rfl⟩ := (regularEquiv e m).surjective j
  simp [RegularRep.regularDiagonal_apply, divNat_regularEquiv, Nat.card_congr e.toEquiv]

theorem relabel_regular_σ (X : OrthogonalSpectrum.{u}) {n m k : ℕ} (h : n + m = k)
    (hG : n * Nat.card G + m * Nat.card G = k * Nat.card G)
    (hK : n * Nat.card K + m * Nat.card K = k * Nat.card K) (x : X.X (n * Nat.card G))
    (v : OnePoint (Fin m → ℝ)) : relabel X (regularEquiv e k)
        (X.σ _ _ _ hG x (OnePoint.map (regularDiagonal G m) v)) =
      X.σ _ _ _ hK (relabel X (regularEquiv e n) x) (OnePoint.map (regularDiagonal K m) v) := by
  rw [relabel_σ hG hK (regularEquiv e n) (regularEquiv e m) (regularEquiv e k) (fun i => ?_)
    fun i => ?_]
  · congr 1
    induction v using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg OnePoint.some (regularDiagonal_eq e m v)
  · refine RegularRep.fin_ext_divNat_modNat ?_ ?_
    · rw [divNat_regularEquiv, RegularRep.divNat_cast_castAdd hG h,
        RegularRep.divNat_cast_castAdd hK h, divNat_regularEquiv]
    · rw [modNat_regularEquiv, RegularRep.modNat_cast_castAdd, RegularRep.modNat_cast_castAdd,
        modNat_regularEquiv]
  · refine RegularRep.fin_ext_divNat_modNat ?_ ?_
    · rw [divNat_regularEquiv, RegularRep.divNat_cast_natAdd hG h,
        RegularRep.divNat_cast_natAdd hK h, divNat_regularEquiv]
    · rw [modNat_regularEquiv, RegularRep.modNat_cast_natAdd, RegularRep.modNat_cast_natAdd,
        modNat_regularEquiv]

theorem act_relabel (X : GSpectrum.{u} K) {n : ℕ} {y : X.V.X (n * Nat.card G)}
    (hy : ∀ g : G, X.V.act _ (regularMatrix G n g) ((X.ρ (e g)).f _ y) = y) (k : K) :
    X.V.act _ (regularMatrix K n k) ((X.ρ k).f _ (relabel X.V (regularEquiv e n) y)) =
      relabel X.V (regularEquiv e n) y := by
  obtain ⟨g, rfl⟩ := e.surjective k
  rw [map_relabel (X.ρ (e g)), ← relabel_act _ (regularMatrix_eq e n g), hy]

/-- The identification of the fixed points under `G` of the restricted action with the fixed points
under `K`. -/
def transport (X : GSpectrum.{u} K) :
    (fixedPointFunctor.{u} G).obj ((Action.res _ e.toMonoidHom).obj X) ⟶
      (fixedPointFunctor.{u} K).obj X where
  f n y := ⟨relabel X.V (regularEquiv e n) y.1, act_relabel e X y.2⟩
  continuous_f _ := ((continuous_relabel _).comp continuous_subtype_val).subtype_mk _
  f_base _ := Subtype.ext (relabel_base _)
  f_act n A y := Subtype.ext (relabel_act _ (tensorOne_eq e n A) y.1)
  f_σ _ _ _ h y v := Subtype.ext (relabel_regular_σ e X.V h _ _ y.1 v)

theorem relabel_symm (s : Fin a ≃ Fin b) (x : X.X b) : relabel X s (relabel X s.symm x) = x := by
  rw [relabel_relabel, Equiv.symm_trans_self, relabel_refl]

theorem symm_relabel (s : Fin a ≃ Fin b) (x : X.X a) : relabel X s.symm (relabel X s x) = x := by
  rw [relabel_relabel, Equiv.self_trans_symm, relabel_refl]

theorem act_relabel_symm (X : GSpectrum.{u} K) {n : ℕ} {y : X.V.X (n * Nat.card K)}
    (hy : ∀ k : K, X.V.act _ (regularMatrix K n k) ((X.ρ k).f _ y) = y) (g : G) :
    X.V.act _ (regularMatrix G n g) ((X.ρ (e g)).f _ (relabel X.V (regularEquiv e n).symm y)) =
      relabel X.V (regularEquiv e n).symm y := by
  refine (Function.LeftInverse.injective (symm_relabel (X := X.V) (regularEquiv e n))) ?_
  rw [relabel_act _ (regularMatrix_eq e n g), ← map_relabel (X.ρ (e g)), relabel_symm, hy]

instance (X : GSpectrum.{u} K) : IsIso (transport e X) :=
  isIso_of_inverse _ fun n => ⟨fun y => ⟨relabel X.V (regularEquiv e n).symm y.1,
    act_relabel_symm e X y.2⟩,
    ((continuous_relabel _).comp continuous_subtype_val).subtype_mk _,
    fun y => Subtype.ext (symm_relabel _ y.1), fun y => Subtype.ext (relabel_symm _ y.1)⟩

/-- The geometric fixed points under `K` are those under an isomorphic group `G` of the restricted
action. -/
def fixedPointIso : Action.res _ e.toMonoidHom ⋙ fixedPointFunctor.{u} G ≅
    fixedPointFunctor.{u} K :=
  NatIso.ofComponents (fun X => asIso (transport e X)) fun f => spectrumHom_ext fun n y =>
    Subtype.ext (map_relabel f.hom (regularEquiv e n) y.1).symm

theorem stableEquivalences_res_iff (H : Subgroup G) {X Y : GSpectrum.{u} K} (f : X ⟶ Y) :
    stableEquivalences ((geometricFixedPointsAt H).map ((Action.res _ e.toMonoidHom).map f)) ↔
      stableEquivalences ((geometricFixedPointsAt (H.map e.toMonoidHom)).map f) := by
  let e' : H ≃* H.map e.toMonoidHom := e.subgroupMap H
  let f' := (Action.res _ (H.map e.toMonoidHom).subtype).map f
  let i : Arrow.mk ((Action.res _ e'.toMonoidHom ⋙ fixedPointFunctor H).map f') ≅
      Arrow.mk ((fixedPointFunctor (H.map e.toMonoidHom)).map f') :=
    Arrow.isoMk ((fixedPointIso e').app _) ((fixedPointIso e').app _)
      ((fixedPointIso e').hom.naturality f').symm
  exact stableEquivalences.arrow_mk_iso_iff i

/-- Genuine equivalences are preserved and detected by restriction along isomorphisms. -/
theorem genuineEquivalences_res_iff {X Y : GSpectrum.{u} K} (f : X ⟶ Y) :
    genuineEquivalences G ((Action.res _ e.toMonoidHom).map f) ↔ genuineEquivalences K f := by
  refine ⟨fun h H => ?_, fun h H => (stableEquivalences_res_iff e H f).2 (h _)⟩
  obtain ⟨H, rfl⟩ : ∃ H' : Subgroup G, H'.map e.toMonoidHom = H :=
    ⟨H.comap e.toMonoidHom, Subgroup.map_comap_eq_self_of_surjective e.surjective H⟩
  exact (stableEquivalences_res_iff e H f).1 (h H)

end ComplementaryLemmas.GenuineTransport
