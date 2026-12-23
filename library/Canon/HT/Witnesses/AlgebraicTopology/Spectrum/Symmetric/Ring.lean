import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Ring

noncomputable section

open SSet SSet.SymmetricSpectrum SSet.OpenCube

/-- `χ_{n,m}(i) = i + m` for `i < n`, `χ_{n,m}(i) = i - n` otherwise. -/
theorem blockShuffle_val (n m : ℕ) (i : Fin (n + m)) :
    (Equiv.Perm.blockShuffle n m i : ℕ) = if (i : ℕ) < n then i + m else i - n := by
  obtain ⟨i, hi⟩ := i
  simp only [Equiv.Perm.blockShuffle, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Nat.add_comm _ _
  · rw [finAddFlip_apply_mk_right (not_lt.1 h) hi]

/-- `(γ + τ)(i) = γ(i)` for `i < n`, `(γ + τ)(i) = n + τ(i - n)` otherwise. -/
theorem blockSum_val (n m : ℕ) (γ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (i : Fin (n + m)) : (Equiv.Perm.blockSum n m (γ, τ) i : ℕ) =
      if h : (i : ℕ) < n then (γ ⟨i, h⟩ : ℕ) else n + (τ ⟨i - n, by omega⟩ : ℕ) := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, dif_pos]
  · simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
      MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
      Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    rw [dif_neg (by omega)]
    congr 3
    ext
    simp only [Nat.add_sub_cancel_left]

/-- On a non-base simplex of `Sⁿ`, `σ` appends an interior coordinate. -/
theorem sphere_σ_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : OpenCube.{u} n k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : CubeInterior k t) :
    (sphereSpectrum.{u}.σ n).app k (some x, t) =
      some ⟨Fin.snoc (α := fun _ => _) x.1 t, Fin.lastCases (by rw [Fin.snoc_last]; exact ht)
        (fun j => by rw [Fin.snoc_castSucc]; exact x.2 j)⟩ := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) x.1 t) = _
  rw [OpenCube.normalize, dif_pos]

/-- On a non-base simplex of `Sⁿ`, `γ ∈ Σₙ` permutes the coordinates. -/
theorem sphere_act_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (γ : Equiv.Perm (Fin n))
    (x : OpenCube.{u} n k) :
    (sphereSpectrum.{u}.act n γ).hom.app k (some x) =
      some ⟨fun i => x.1 (γ.symm i), fun _ => x.2 _⟩ := by
  change OpenCube.normalize (fun i => x.1 (γ.symm i)) = _
  rw [OpenCube.normalize, dif_pos]

/-- `Fin.append` read on values. -/
theorem append_val {α : Type*} {n m k : ℕ} (h : n + m = k) (a : Fin n → α) (b : Fin m → α)
    (i : Fin k) : Fin.append a b (Fin.cast h.symm i) =
      if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.cast_eq_self, Fin.append_left, dif_pos (by simp)]
    rfl
  · rw [Fin.cast_eq_self, Fin.append_right, dif_neg (by simp)]
    congr 1
    ext
    simp

/-- `Fin.snoc` read on values. -/
theorem snoc_val {α : Type*} {n : ℕ} (a : Fin n → α) (t : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) a t i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else t := by
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last, dif_neg (by simp)]
  · rw [Fin.snoc_castSucc, dif_pos (by simp)]
    rfl

/-- `χ_{m,n}` transported to `Σ_k`, read on values. -/
theorem blockShuffleTo_val (m n k : ℕ) (h : m + n = k) (i : Fin k) :
    (Equiv.Perm.blockShuffleTo m n k h i : ℕ) = if (i : ℕ) < m then i + n else i - m := by
  subst h
  simp only [Equiv.Perm.blockShuffleTo, Equiv.permCongr_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, blockShuffle_val]

/-- A tuple with a boundary coordinate normalizes to the basepoint. -/
theorem normalize_none {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (h : ¬ ∀ i, CubeInterior k (v i)) : normalize v = none := dif_neg h

/-- Concatenation with the basepoint is the basepoint. -/
theorem mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
  cases x <;> rfl

/-- `σ(v, t)` is the basepoint when the circle coordinate `t` lies on `∂Δ[1]`. -/
theorem sphere_σ_none {n : ℕ} {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    (sphereSpectrum.{u}.σ n).app j (some v, t) = none := by
  change normalize _ = none
  exact normalize_none _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))

/-- The concatenation bimorphism `μ : (S, S) → S`, `μ_{p,q}(v, w) = (v, w)`, of the simplicial
sphere spectrum (the multiplication of the sphere ring spectrum).
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8, §5.1. -/
def sphereMulBim : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  b p q k h := sphereLevelμ p q k h
  base_left p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left p q k h
  base_right p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right p q k h
  equivariant p q k h γ τ := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q k h γ τ
  σ_right p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
    change mul rfl x ((sphereSpectrum.{u}.σ q).app j (y, t)) =
      (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [sphere_σ_some w t ht]
          change _ = (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t)
          rw [sphere_σ_some _ t ht]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast _ i) =
            Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast _ i)) t i
          simp only [Nat.add_eq, append_val, snoc_val]
          split_ifs <;> first | omega | rfl
        · rw [sphere_σ_none w t ht, mul_none]
          exact (sphere_σ_none (append rfl v w) t ht).symm
  σ_left p q := by
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
    change (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t) =
      (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
          (mul (Nat.add_right_comm p 1 q) ((sphereSpectrum.{u}.σ p).app j (x, t)) y)
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none =>
        generalize (sphereSpectrum.{u}.σ p).app j (some v, t) = z
        cases z <;> rfl
      | some w =>
        by_cases ht : CubeInterior j t
        · rw [sphere_σ_some v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_some _ t ht]
          change _ = (sphereSpectrum.{u}.act (p + q + 1) _).hom.app j (some (append _ _ w))
          rw [sphere_act_some]
          refine congrArg some (Subtype.ext (funext fun i => ?_))
          obtain ⟨i, rfl⟩ := (Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))).surjective i
          simp only [append, Equiv.symm_apply_apply]
          have hv := blockSum_val p (q + 1) 1
            (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i
          simp only [Equiv.Perm.one_apply, blockShuffleTo_val] at hv
          generalize Equiv.Perm.blockSum p (q + 1)
            (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i = c at hv ⊢
          rw [snoc_val, append_val (Nat.add_right_comm p 1 q)]
          simp only [append_val, snoc_val]
          split_ifs at hv ⊢ <;> first | omega | rfl |
            exact congrArg _ (Fin.ext (by simp only; omega))
        · rw [sphere_σ_none v t ht]
          change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
          rw [sphere_σ_none _ t ht]
          rfl

/-- `lift id` is the identity of `Sⁿ`. -/
theorem lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k)) :
    lift id x = x := by
  cases x with
  | none => rfl
  | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)

/-- `lift G ∘ lift F = lift (G ∘ F)` when `G` reflects interior tuples. -/
theorem lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
    (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
    (x : Option (OpenCube.{u} n k)) : lift G (lift F x) = lift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    by_cases h : ∀ i, CubeInterior k' (F v.1 i)
    · exact congrArg (lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
    · exact (congrArg (lift G) (dif_neg h : normalize (F v.1) = none)).trans
        (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm

/-- The iterated structure map of `S` appends the coordinates,
`σ^m(x, w) = (x, w₁, …, wₘ)`. -/
theorem sphere_iter (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (x : (sphereLevel.{u} n).obj k) w,
    iterStructureMap sphereLevelσ n k m x w = lift (fun v => Fin.append v w) x := by
  have interior_of_snoc {n : ℕ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
      (t : (Δ[1] : SSet.{u}).obj k)
      (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j)) (i : Fin n) :
      CubeInterior k (v i) := by
    simpa only [Fin.snoc_castSucc] using h i.castSucc
  intro m
  induction m with
  | zero =>
    intro x w
    exact ((congrArg (lift · x) (funext fun v => funext fun i => Fin.append_left v w i)).trans
      (lift_id x)).symm
  | succ m ih =>
    intro x w
    have e1 := congrArg (lift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (ih x (Fin.init w))
    have e2 := lift_lift (fun v => Fin.append v (Fin.init w))
      (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (interior_of_snoc (t := w (Fin.last m))) x
    exact e1.trans (e2.trans (congrArg (lift · x) (funext fun v =>
      (Fin.append_snoc v (Fin.init w) (w (Fin.last m))).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self w)))))

/-- The right unit law of `S`, `μ_{p,q}(x, v) = σ^q(x, v)`. -/
theorem sphere_mul_one (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (sphereLevel.{u} p).obj k)
    (v : OpenCube.{u} q k) :
    mul rfl x (some v) = iterStructureMap sphereLevelσ p k q x v.1 := by
  rw [sphere_iter]
  cases x with
  | none => rfl
  | some u =>
    exact (dif_pos (append rfl u v).2 : normalize _ = _).symm

/-- The commutativity of `S`, `μ_{q,p}(y, x) = χ_{p,q} μ_{p,q}(x, y)`. -/
theorem sphere_mul_comm (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (sphereLevel.{u} p).obj k)
    (y : (sphereLevel.{u} q).obj k) :
    mul (Nat.add_comm q p) y x =
      (sphereSpectrum.{u}.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k (mul rfl x y) := by
  cases x with
  | none => cases y <;> rfl
  | some v =>
    cases y with
    | none => rfl
    | some w =>
      change some (append _ w v) = (sphereSpectrum.{u}.act (p + q) _).hom.app k
        (some (append rfl v w))
      rw [sphere_act_some]
      refine congrArg some (Subtype.ext (funext fun i => ?_))
      obtain ⟨i, rfl⟩ := (Equiv.Perm.blockShuffle p q).surjective i
      simp only [append, Equiv.symm_apply_apply]
      have hv := blockShuffle_val p q i
      generalize Equiv.Perm.blockShuffle p q i = c at hv ⊢
      rw [append_val (Nat.add_comm q p), append_val rfl]
      split_ifs at hv ⊢ <;> first | omega | exact congrArg _ (Fin.ext (by simp only; omega))

/-- The sphere spectrum `S` as a symmetric ring spectrum: multiplication the concatenation
bimorphism `(S, S) → S`, unit the identity `S → S`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4, §5.3.
See more: Schwede, Symmetric spectra, Example 1.8. -/
def sphereSmashMonoid : SmashMonoid.{u} where
  X := sphereSpectrum.{u}
  mul := sphereMulBim
  one := 𝟙 sphereSpectrum.{u}
  mul_assoc p q r := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_assoc p q r
  mul_one p q k x v := sphere_mul_one p q k x v
  one_mul p q k x v := (sphere_mul_comm p q k x (some v)).trans
    (congrArg (fun z => (sphereSpectrum.{u}.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k z)
      (sphere_mul_one p q k x v))

/-- The sphere spectrum `S` as a commutative symmetric ring spectrum: concatenation of
coordinates commutes with the twist up to the shuffle `χ_{p,q}`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4, §5.3.
See more: Schwede, Symmetric spectra, Example 1.8. -/
def sphereCommSmashMonoid : CommSmashMonoid.{u} where
  toSmashMonoid := sphereSmashMonoid.{u}
  mul_comm p q := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ =>
    sphere_mul_comm p q k x y)

/-- The sphere ring spectrum is not degenerate: in level `0` the product of the non-base vertex
of `S⁰` with itself is not the basepoint. -/
theorem sphereSmashMonoid_mul_ne_base :
    (sphereSmashMonoid.{u}.mul.b 0 0 0 rfl).app (Opposite.op ⦋0⦌)
      ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, some ⟨Fin.elim0, fun i => i.elim0⟩⟩ ≠
        (sphereSmashMonoid.{u}.X.base 0).app (Opposite.op ⦋0⦌) PUnit.unit :=
  Option.some_ne_none _

end

end HT.Witnesses.AlgebraicTopology.Spectrum.Symmetric.Ring

