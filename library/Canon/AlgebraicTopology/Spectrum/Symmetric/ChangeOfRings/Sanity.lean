import Canon.AlgebraicTopology.Spectrum.Symmetric.ChangeOfRings

open CategoryTheory MonoidalCategory Limits Opposite OnePoint TensorProduct Topology

universe u

namespace SymmetricRingSpectrum.ChangeOfRingsSanity

variable {S R : SymmetricRingSpectrum.{u}}

/-- Bimorphisms with the same maps `b_{p,q}` are equal. -/
theorem bimorphism_ext {X Y Z : SymmetricSpectrum.{u}} {b c : X.Bimorphism Y Z}
    (h : ∀ p q k hk x y, b.b p q k hk x y = c.b p q k hk x y) : b = c := by
  cases b; cases c
  congr
  funext p q k hk x y
  exact h p q k hk x y

/-- `χ_{a,b}` and `χ_{b,a}` (transported to `Σ_k`) are inverse. -/
theorem blockShuffleTo_mul_blockShuffleTo (a b k : ℕ) (h₁ : a + b = k) (h₂ : b + a = k) :
    Equiv.Perm.blockShuffleTo a b k h₁ * Equiv.Perm.blockShuffleTo b a k h₂ = 1 := by
  subst h₂
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, Equiv.Perm.mul_apply,
    Equiv.permCongr_apply, Equiv.trans_apply, Equiv.Perm.one_apply, finCongr_symm,
    finCongr_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.cast_eq_self, finAddFlip_apply_castAdd, Fin.cast_natAdd, Fin.cast_addNat,
      finAddFlip_apply_natAdd, Fin.cast_cast, Fin.val_castAdd]
  · simp only [Fin.cast_eq_self, finAddFlip_apply_natAdd, Fin.cast_cast, finAddFlip_apply_castAdd,
      Fin.cast_natAdd, Fin.cast_addNat, Fin.val_natAdd]

/-- `χ_{1,q}` (transported to `Σ_{q+1}`) inverts `χ_{q,1}`. -/
theorem blockShuffleTo_mul_blockShuffle (q : ℕ) :
    Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q) * Equiv.Perm.blockShuffle q 1 = 1 := by
  ext i
  simp only [Equiv.Perm.blockShuffleTo, Equiv.Perm.blockShuffle, finAddFlip, Equiv.Perm.coe_mul,
    Equiv.coe_trans, Equiv.sumComm_apply, Function.comp_apply, finCongr_apply,
    Equiv.permCongr_apply, finCongr_symm, Fin.cast_cast, Fin.cast_eq_self, Equiv.trans_apply,
    Equiv.symm_apply_apply, Sum.swap_swap, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq]

/-- `1 × γ ∈ Σ₀ × Σ_q` is `γ` (transported along `0 + q = q`). -/
theorem permCongr_blockSum_zero_left (q : ℕ) (h : 0 + q = q) (γ : Equiv.Perm (Fin q)) :
    (finCongr h).permCongr (Equiv.Perm.blockSum 0 q (1, γ)) = γ := by
  ext i
  simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
  rw [show Fin.cast h.symm i = Fin.natAdd 0 i from Fin.ext (Nat.zero_add _).symm]
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd,
    Nat.zero_add]

/-- `γ × 1 ∈ Σ_p × Σ₀` is `γ`. -/
theorem permCongr_blockSum_zero_right (p : ℕ) (γ : Equiv.Perm (Fin p)) :
    (finCongr (rfl : p + 0 = p)).permCongr (Equiv.Perm.blockSum p 0 (γ, 1)) = γ := by
  ext i
  change ((Equiv.Perm.blockSum p 0 (γ, 1) (Fin.castAdd 0 i) : Fin (p + 0)) : ℕ) = γ i
  simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
    Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd]

/-- A slice `y ↦ F(x, y)` of a k-continuous map is continuous on a k-space. -/
theorem continuous_slice_right {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactlyGeneratedSpace Y] {F : X × Y → Z} (hF : KContinuous.{u} F)
    (x : X) : Continuous fun y => F (x, y) :=
  continuous_from_uCompactlyGeneratedSpace _ fun _ g => hF ((ContinuousMap.const _ x).prodMk g)

/-- A slice `x ↦ F(x, y)` of a k-continuous map is continuous on a k-space. -/
theorem continuous_slice_left {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [CompactlyGeneratedSpace X] {F : X × Y → Z} (hF : KContinuous.{u} F)
    (y : Y) : Continuous fun x => F (x, y) :=
  continuous_from_uCompactlyGeneratedSpace _ fun _ g => hF (g.prodMk (ContinuousMap.const _ y))

/-- Associativity of a module action with arbitrary names for the degrees. -/
theorem α_assoc' {T : SymmetricRingSpectrum.{u}} (M : T.RightModule) {n m p k₁ k₂ k : ℕ}
    (h₁ : n + m = k₁) (h₂ : m + p = k₂) (h : k₁ + p = k) (h' : n + k₂ = k) (x : M.M n)
    (y : T.R m) (z : T.R p) :
    M.α k₁ p k h (M.α n m k₁ h₁ x y) z = M.α n k₂ k h' x (T.μ m p k₂ h₂ y z) := by
  subst h₁ h₂ h
  exact M.α_assoc n m p x y z

/-- The second bilinearity law of a module action,
`σ(α(x, y), t) = (1 + χ_{1,q}) α(σ(x, t), y)`. -/
theorem α_σ_left {T : SymmetricRingSpectrum.{u}} (M : T.RightModule) (p q : ℕ) (x : M.M p)
    (y : T.R q) (t : sphere 1) :
    M.α (p + q) 1 (p + q + 1) rfl (M.α p q (p + q) rfl x y) (T.ι₁ t) =
      M.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
        (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))
        (M.α (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) (M.α p 1 (p + 1) rfl x (T.ι₁ t))
          y) := by
  rw [α_assoc' M rfl (Nat.add_comm 1 q) (Nat.add_right_comm p 1 q) rfl, ← T.μ_central q y t,
    ← congrArg (M.α p (q + 1) (p + q + 1) rfl · _) (show M.act p 1 x = x from
      congrArg (fun f : M.M p ≃ₜ M.M p => f x) (map_one (M.act p))),
    M.α_equivariant, ← M.α_assoc p q 1 x y (T.ι₁ t)]
  show _ = (M.act (p + q + 1) _ * M.act (p + q + 1) _) _
  rw [← map_mul, show (finCongr (rfl : p + (q + 1) = p + q + 1)).permCongr
      (Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1)) =
      Equiv.Perm.blockSum p (q + 1) (1, Equiv.Perm.blockShuffle q 1) from rfl, ← map_mul,
    Prod.mk_mul_mk, one_mul, blockShuffleTo_mul_blockShuffle, Prod.mk_one_one, map_one, map_one]
  rfl

/-- `f^*M` has the structure maps of `M`: `σ(x, t) = α(x, f(ι₁ t)) = α(x, ι₁ t)`, so the same
underlying symmetric spectrum (Schwede, on restriction of scalars along a ring map).
Catalogue: ht-con-restriction-of-scalars-3. -/
theorem restrictScalars_σ (f : S ⟶ R) (M : R.RightModule) (n : ℕ) (x : M.M n) (t : sphere 1) :
    (RightModule.toSymmetricSpectrum S ((restrictScalars f).obj M)).σ n x t =
      (RightModule.toSymmetricSpectrum R M).σ n x t :=
  congrArg (M.α n 1 (n + 1) rfl x) (f.f_ι₁ t)

/-- Restriction along the identity `R → R` is the identity on modules.
Catalogue: ht-con-restriction-of-scalars-3. -/
theorem restrictScalars_id_obj (M : R.RightModule) : (restrictScalars (𝟙 R)).obj M = M := rfl

/-- The identity of `R`, read as a map `R^op → R^op`, is the identity of `R^op`.
Catalogue: ht-con-restriction-of-scalars-3. -/
theorem hom_op_id : Hom.op (𝟙 R) = 𝟙 R.op := rfl

/-- The universal bimorphism `N × R → f_*N` is `R`-linear for the right multiplication of `R`:
`x ∧ µ(r, r') = α(x ∧ r, r')` (the right `R`-action of `N ∧_S R`).
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalars_universal_linear (f : S ⟶ R) (N : S.RightModule)
    [(extendScalarsCorep f N).IsCorepresentable] (p q m : ℕ) (x : N.M p) (r : R.R q)
    (r' : R.R m) :
    ((extendScalarsCorep f N).corepresentableBy.homEquiv (𝟙 (extendScalars f N))).1.1.b
        p (q + m) (p + q + m) (Nat.add_assoc p q m).symm x (R.μ q m (q + m) rfl r r') =
      (extendScalars f N).α (p + q) m (p + q + m) rfl
        (((extendScalarsCorep f N).corepresentableBy.homEquiv (𝟙 (extendScalars f N))).1.1.b
          p q (p + q) rfl x r) r' :=
  ((extendScalarsCorep f N).corepresentableBy.homEquiv (𝟙 (extendScalars f N))).2 p q m x r r'

/-- Degenerate case: `f_*∗ = ∗`: if every `N_p` is a point, `f_*N` is initial in `mod-R`.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalars_hom_subsingleton (f : S ⟶ R) (N : S.RightModule)
    [(extendScalarsCorep f N).IsCorepresentable] (hN : ∀ p, Subsingleton (N.M p))
    (M : R.RightModule) : Subsingleton (extendScalars f N ⟶ M) :=
  ⟨fun _ _ => (extendScalarsCorep f N).corepresentableBy.homEquiv.injective <| Subtype.ext <|
    Subtype.ext <| bimorphism_ext fun p q k hk x y => by
      obtain rfl : x = N.base p := (hN p).elim _ _
      exact (SymmetricSpectrum.Bimorphism.base_left _ p q k hk y).trans
        (SymmetricSpectrum.Bimorphism.base_left _ p q k hk y).symm⟩

/-- `f_*N` is generated by `N` as an `R`-module: `Hom_R(f_*N, M) → Hom_S(N, f^*M)`,
`φ ↦ (x ↦ φ(x ∧ ι₀))`, is injective (the unit `N → f^*f_*N` of `f_* ⊣ f^*`, read on maps).
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalars_hom_injective (f : S ⟶ R) (N : S.RightModule)
    [(extendScalarsCorep f N).IsCorepresentable] (M : R.RightModule) :
    Function.Injective fun (φ : extendScalars f N ⟶ M) (p : ℕ) (x : N.M p) => φ.f p
      (((extendScalarsCorep f N).corepresentableBy.homEquiv (𝟙 (extendScalars f N))).1.1.b
        p 0 p rfl x (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))) := by
  intro φ ψ h
  set u := (extendScalarsCorep f N).corepresentableBy.homEquiv (𝟙 (extendScalars f N))
  have hu (χ : extendScalars f N ⟶ M) :
      (extendScalarsCorep f N).corepresentableBy.homEquiv χ = (extendScalarsCorep f N).map χ u :=
    (extendScalarsCorep f N).corepresentableBy.homEquiv_comp χ (𝟙 _)
  refine (extendScalarsCorep f N).corepresentableBy.homEquiv.injective ?_
  rw [hu, hu]
  refine Subtype.ext <| Subtype.ext <| bimorphism_ext fun p q k hk x y => ?_
  subst hk
  have hx := congrFun (congrFun h p) x
  have lin (χ : extendScalars f N ⟶ M) : χ.f (p + q) (u.1.1.b p (0 + q) (p + 0 + q)
      (Nat.add_assoc p 0 q).symm x (R.μ 0 q (0 + q) rfl (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) y)) =
      M.α p q (p + q) rfl (χ.f p (u.1.1.b p 0 p rfl x (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)))) y :=
    (congrArg (χ.f _) (u.2 p 0 q x _ y)).trans (χ.f_α _ _ _ _ _ _)
  have key : ∀ (m : ℕ) (e : 0 + q = m) (hm : p + m = p + q),
      φ.f (p + q) (u.1.1.b p m (p + q) hm x (R.μ 0 q m e (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) y)) =
      ψ.f (p + q) (u.1.1.b p m (p + q) hm x
        (R.μ 0 q m e (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) y)) := by
    rintro _ rfl hm
    exact (lin φ).trans ((congrArg (fun z => M.α p q (p + q) rfl z y) hx).trans (lin ψ).symm)
  have e₁ := R.μ_unit_left q y
  exact (congrArg (fun z => φ.f (p + q) (u.1.1.b p q (p + q) rfl x z)) e₁).symm.trans
    ((key q (Nat.zero_add q) rfl).trans
      (congrArg (fun z => ψ.f (p + q) (u.1.1.b p q (p + q) rfl x z)) e₁))

/-- `R` as a left `S`-module through `f`: `s · r = µ(f(s), r)` (Schwede's `R` regarded as a left
`S`-module via `f`).
Catalogue: ht-con-extension-of-scalars-2. -/
theorem leftModuleVia_smul (f : S ⟶ R) (q m : ℕ) (y : R.R q) (s : S.R m) :
    (leftModuleVia f).act (m + q) (Equiv.Perm.blockShuffleTo q m (m + q) (Nat.add_comm q m))
      ((leftModuleVia f).α q m (m + q) (Nat.add_comm q m) y s) =
        R.μ m q (m + q) rfl (f.f m s) y := by
  show R.act (m + q) _ (R.act (m + q) _ (R.μ m q (m + q) _ (f.f m s) y)) = _
  rw [← Homeomorph.mul_apply, ← map_mul, blockShuffleTo_mul_blockShuffleTo, map_one]
  rfl

/-- The underlying spectrum of `R` as a left `S`-module has the structure maps of `R`:
`σ(y, t) = χ_{1,q} µ(ι₁ t, y) = µ(y, ι₁ t)` (centrality).
Catalogue: ht-con-extension-of-scalars-2. -/
theorem leftModuleVia_σ (f : S ⟶ R) (q : ℕ) (y : R.R q) (t : sphere 1) :
    (RightModule.toSymmetricSpectrum S.op (leftModuleVia f)).σ q y t =
      R.μ q 1 (q + 1) rfl y (R.ι₁ t) := by
  show R.act (q + 1) _ (R.μ 1 q (q + 1) _ (f.f 1 (S.ι₁ t)) y) = _
  rw [f.f_ι₁, ← R.μ_central q y t, ← Homeomorph.mul_apply, ← map_mul,
    blockShuffleTo_mul_blockShuffle, map_one]
  rfl

/-- `f_*S ≅ R`: `R`, with the universal bimorphism `(s, r) ↦ µ(f(s), r)`, corepresents the
`S`-balanced `R`-linear bimorphisms `(S, R) → −`; the inverse sends `b` to `r ↦ α(b(ι₀, ι₀), r)`.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalarsCorep_self_corepresentableBy (f : S ⟶ R) :
    Nonempty ((extendScalarsCorep f S.toRightModule).CorepresentableBy R.toRightModule) := by
  let ι₀S := S.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)
  let ι₀R := R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)
  let toB (M : R.RightModule) (φ : R.toRightModule ⟶ M) :
      (extendScalarsCorep f S.toRightModule).obj M :=
    ⟨⟨⟨fun p q k h s r => φ.f k (R.μ p q k h (f.f p s) r),
      fun p q k h => ContinuousGeneratedBy.comp (φ.f k).continuous.continuousGeneratedBy
        (ContinuousGeneratedBy.comp (R.kcont_μ p q k h)
          (((f.f p).continuous.prodMap continuous_id).continuousGeneratedBy)),
      fun p q k h y => (congrArg (fun z => φ.f k (R.μ p q k h z y)) (f.f_base p)).trans
        ((congrArg (φ.f k) (R.μ_base_left p q k h y)).trans (φ.f_base k)),
      fun p q k h x => (congrArg (φ.f k) (R.μ_base_right p q k h _)).trans (φ.f_base k),
      fun p q k h γ τ x y => (congrArg (fun z => φ.f k (R.μ p q k h z _)) (f.f_act p γ x)).trans
        ((congrArg (φ.f k) (R.μ_equivariant p q k h γ τ _ y)).trans (φ.f_act k _ _)),
      fun p q x y t => (congrArg (fun z => φ.f _ (R.μ p (q + 1) (p + q + 1) rfl (f.f p x) z))
        (leftModuleVia_σ f q y t)).trans ((congrArg (φ.f _)
          (R.μ_assoc p q 1 (f.f p x) y (R.ι₁ t)).symm).trans
            (φ.f_α (p + q) 1 (p + q + 1) rfl _ (R.ι₁ t))),
      fun p q x y t => (φ.f_α (p + q) 1 (p + q + 1) rfl _ (R.ι₁ t)).symm.trans
        ((congrArg (φ.f _) (α_σ_left R.toRightModule p q (f.f p x) y t)).trans
          ((φ.f_act _ _ _).trans (congrArg (fun z => M.act (p + q + 1) _
            (φ.f _ (R.μ (p + 1) q (p + q + 1) _ z y)))
              ((f.f_μ p 1 (p + 1) rfl x (S.ι₁ t)).trans
                (congrArg (R.μ p 1 (p + 1) rfl (f.f p x)) (f.f_ι₁ t))).symm)))⟩,
      fun p m q x r y => (congrArg (fun z => φ.f _ (R.μ (p + m) q (p + m + q) rfl z y))
        (f.f_μ p m (p + m) rfl x r)).trans ((congrArg (φ.f _) (R.μ_assoc p m q _ _ y)).trans
          (congrArg (fun z => φ.f _ (R.μ p (m + q) (p + m + q) _ (f.f p x) z))
            (leftModuleVia_smul f q m y r).symm))⟩,
      fun p q m x r r' => (congrArg (φ.f _) (R.μ_assoc p q m _ r r').symm).trans
        (φ.f_α (p + q) m (p + q + m) rfl _ r')⟩
  let ofB (M : R.RightModule) (b : (extendScalarsCorep f S.toRightModule).obj M) :
      R.toRightModule ⟶ M :=
    ⟨fun q => ⟨fun r => M.α 0 q q (Nat.zero_add q) (b.1.1.b 0 0 0 rfl ι₀S ι₀R) r,
      haveI := R.cg q; continuous_slice_right (M.kcont_α 0 q q _) _⟩,
      fun q => M.α_base_right 0 q q _ _,
      fun q γ r => (congrArg (fun z => M.α 0 q q _ z (R.act q γ r))
        (show M.act 0 1 _ = _ from congrArg (fun e : M.M 0 ≃ₜ M.M 0 => e _)
          (map_one (M.act 0)))).symm.trans ((M.α_equivariant 0 q q _ 1 γ _ r).trans
            (congrArg (fun ρ => M.act q ρ _) (permCongr_blockSum_zero_left q _ γ))),
      fun q m k h r r' => by
        subst h
        exact (α_assoc' M (Nat.zero_add q) rfl rfl (Nat.zero_add _) _ r r').symm⟩
  have hl : ∀ M φ, ofB M (toB M φ) = φ := by
    intro M φ
    refine RightModule.Hom.ext (funext fun q => ContinuousMap.ext fun r => ?_)
    show M.α 0 q q _ (φ.f 0 (R.μ 0 0 0 rfl (f.f 0 ι₀S) ι₀R)) r = φ.f q r
    rw [f.f_ι₀, R.μ_unit_right]
    exact (φ.f_α 0 q q _ _ r).symm.trans (congrArg (φ.f q) (R.μ_unit_left q r))
  have hr : ∀ M b, toB M (ofB M b) = b := by
    intro M b
    refine Subtype.ext <| Subtype.ext <| bimorphism_ext fun p q k h s r => ?_
    subst h
    have bal : ∀ k₁ (h₁ : 0 + p = k₁) K (hK : k₁ + q = K) (hK' : 0 + (p + q) = K),
        b.1.1.b k₁ q K hK (S.μ 0 p k₁ h₁ ι₀S s) r = b.1.1.b 0 (p + q) K hK' ι₀S
          ((leftModuleVia f).act (p + q) (Equiv.Perm.blockShuffleTo q p (p + q)
            (Nat.add_comm q p)) ((leftModuleVia f).α q p (p + q) (Nat.add_comm q p) r s)) := by
      intro k₁ h₁; subst h₁; intro K hK; subst hK; intro _
      exact b.1.2 0 p q ι₀S s r
    have lin : ∀ k₂ (h₂ : 0 + (p + q) = k₂) K (hK : 0 + k₂ = K) (hK' : 0 + (p + q) = K)
        (z : R.R (p + q)), b.1.1.b 0 k₂ K hK ι₀S (R.μ 0 (p + q) k₂ h₂ ι₀R z) =
          M.α 0 (p + q) K hK' (b.1.1.b 0 0 0 rfl ι₀S ι₀R) z := by
      intro k₂ h₂; subst h₂; intro K hK hK'; subst hK'; intro z
      exact b.2 0 0 (p + q) ι₀S ι₀R z
    show M.α 0 (p + q) (p + q) _ _ (R.μ p q (p + q) rfl (f.f p s) r) = _
    refine (lin (p + q) (Nat.zero_add _) (p + q) (Nat.zero_add _) _ _).symm.trans ?_
    rw [R.μ_unit_left, ← leftModuleVia_smul f q p r s,
      ← bal p (Nat.zero_add p) (p + q) rfl (Nat.zero_add _)]
    exact congrArg (fun z => b.1.1.b p q (p + q) rfl z r) (S.μ_unit_left p s)
  exact ⟨{ homEquiv := ⟨toB _, ofB _, hl _, hr _⟩, homEquiv_comp := fun _ _ => rfl }⟩

/-- Helper instance: `extendScalarsCorep f S` is corepresentable (by `R`). -/
instance extendScalarsCorep_self_isCorepresentable (f : S ⟶ R) :
    (extendScalarsCorep f S.toRightModule).IsCorepresentable := by
  obtain ⟨e⟩ := extendScalarsCorep_self_corepresentableBy f
  exact e.isCorepresentable

/-- `f_*S ≅ R`, extension of scalars of `S` as a right module over itself is `R`.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalars_self (f : S ⟶ R) :
    Nonempty (extendScalars f S.toRightModule ≅ R.toRightModule) := by
  obtain ⟨e⟩ := extendScalarsCorep_self_corepresentableBy f
  exact ⟨(extendScalarsCorep f S.toRightModule).corepresentableBy.uniqueUpToIso e⟩

/-- Precomposition with the identity of `N` is the identity on bimorphisms.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalarsCorepMap_id (f : S ⟶ R) (N : S.RightModule) :
    extendScalarsCorepMap f (𝟙 N) = 𝟙 _ := rfl

/-- `f_*(𝟙 N) = 𝟙`.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalarsMap_id (f : S ⟶ R) (N : S.RightModule)
    [(extendScalarsCorep f N).IsCorepresentable] : extendScalarsMap f (𝟙 N) = 𝟙 _ :=
  (extendScalarsCorep f N).corepresentableBy.homEquiv.symm_apply_apply _

/-- The universal bimorphism is natural in `N`: `f_*(g)(x ∧ r) = g(x) ∧ r`.
Catalogue: ht-con-extension-of-scalars-2. -/
theorem extendScalarsFunctor_map_universal (f : S ⟶ R)
    [∀ N, (extendScalarsCorep f N).IsCorepresentable] {N N' : S.RightModule} (g : N ⟶ N')
    (p q k : ℕ) (h : p + q = k) (x : N.M p) (r : R.R q) :
    ((extendScalarsFunctor f).map g).f k ((extendScalarsCorep f N).coreprx.1.1.b p q k h x r) =
      (extendScalarsCorep f N').coreprx.1.1.b p q k h (g.f p x) r := by
  have H : (extendScalarsCorep f N).map (extendScalarsMap f g) (extendScalarsCorep f N).coreprx =
      (extendScalarsCorepMap f g).app _ (extendScalarsCorep f N').coreprx :=
    ((extendScalarsCorep f N).corepresentableBy.homEquiv_comp _ (𝟙 _)).symm.trans
      ((congrArg _ (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
  exact congrArg (fun b => b.1.1.b p q k h x r) H

/-- The universal bimorphism `f^!N × R → N` is balanced for the left multiplication of `R`:
`ev(α(φ, r), r') = ev(φ, µ(r, r'))` (the right `R`-action of `Hom_S(R, N)`).
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalars_universal_balanced (f : S ⟶ R) (N : S.RightModule)
    [(coextendScalarsRep f N).IsRepresentable] (p m q : ℕ) (x : (coextendScalars f N).M p)
    (r : R.R m) (r' : R.R q) :
    ((coextendScalarsRep f N).representableBy.homEquiv (𝟙 (coextendScalars f N))).1.1.b
        (p + m) q (p + m + q) rfl ((coextendScalars f N).α p m (p + m) rfl x r) r' =
      ((coextendScalarsRep f N).representableBy.homEquiv (𝟙 (coextendScalars f N))).1.1.b
        p (m + q) (p + m + q) (Nat.add_assoc p m q).symm x (R.μ m q (m + q) rfl r r') :=
  ((coextendScalarsRep f N).representableBy.homEquiv (𝟙 (coextendScalars f N))).2 p m q x r r'

/-- Degenerate case: `f^!∗ = ∗`: if every `N_p` is a point, `f^!N` is terminal in `mod-R`.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalars_hom_subsingleton (f : S ⟶ R) (N : S.RightModule)
    [(coextendScalarsRep f N).IsRepresentable] (hN : ∀ p, Subsingleton (N.M p))
    (M : R.RightModule) : Subsingleton (M ⟶ coextendScalars f N) :=
  ⟨fun _ _ => (coextendScalarsRep f N).representableBy.homEquiv.injective <| Subtype.ext <|
    Subtype.ext <| bimorphism_ext fun _ _ k _ _ _ => (hN k).elim _ _⟩

/-- `f^!N` is cogenerated by evaluation at the unit: `Hom_R(M, f^!N) → Hom_S(f^*M, N)`,
`φ ↦ (x ↦ ev(φ(x), ι₀))`, is injective (the counit `f^*f^!N → N` of `f^* ⊣ f^!`, read on maps).
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalars_hom_injective (f : S ⟶ R) (N : S.RightModule)
    [(coextendScalarsRep f N).IsRepresentable] (M : R.RightModule) :
    Function.Injective fun (φ : M ⟶ coextendScalars f N) (p : ℕ) (x : M.M p) =>
      ((coextendScalarsRep f N).representableBy.homEquiv (𝟙 (coextendScalars f N))).1.1.b
        p 0 p rfl (φ.f p x) (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) := by
  intro φ ψ h
  set e := (coextendScalarsRep f N).representableBy.homEquiv (𝟙 (coextendScalars f N))
  have he (χ : M ⟶ coextendScalars f N) :
      (coextendScalarsRep f N).representableBy.homEquiv χ = (coextendScalarsRep f N).map χ.op e :=
    (coextendScalarsRep f N).representableBy.homEquiv_comp χ (𝟙 _)
  refine (coextendScalarsRep f N).representableBy.homEquiv.injective ?_
  rw [he, he]
  refine Subtype.ext <| Subtype.ext <| bimorphism_ext fun p q k hk x y => ?_
  subst hk
  have bal (χ : M ⟶ coextendScalars f N) : e.1.1.b p q (p + q) rfl (χ.f p x) y =
      e.1.1.b (p + q) 0 (p + q) rfl (χ.f (p + q) (M.α p q (p + q) rfl x y))
        (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) :=
    ((congrArg (fun z => e.1.1.b p q (p + q) rfl (χ.f p x) z) (R.μ_unit_right q y)).symm.trans
      (e.2 p q 0 (χ.f p x) y (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))).symm).trans
      (congrArg (fun z => e.1.1.b (p + q) 0 (p + q) rfl z (R.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)))
        (χ.f_α p q (p + q) rfl x y).symm)
  exact (bal φ).trans ((congrFun (congrFun h _) _).trans (bal ψ).symm)

/-- `(𝟙_S)^!N ≅ N`: `N`, with the universal bimorphism `(x, s) ↦ α(x, s)`, represents the
`S`-linear `S`-balanced bimorphisms `(−, S) → N`; the inverse sends `b` to `x ↦ b(x, ι₀)`.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalarsRep_id_representableBy (N : S.RightModule) :
    Nonempty ((coextendScalarsRep (𝟙 S) N).RepresentableBy N) := by
  let ι₀S := S.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)
  let toB (M : S.RightModule) (φ : M ⟶ N) : (coextendScalarsRep (𝟙 S) N).obj (Opposite.op M) :=
    ⟨⟨⟨fun p q k h x s => φ.f k (M.α p q k h x s),
      fun p q k h => ContinuousGeneratedBy.comp (φ.f k).continuous.continuousGeneratedBy
        (M.kcont_α p q k h),
      fun p q k h y => (congrArg (φ.f k) (M.α_base_left p q k h y)).trans (φ.f_base k),
      fun p q k h x => (congrArg (φ.f k) (M.α_base_right p q k h x)).trans (φ.f_base k),
      fun p q k h γ τ x y => (congrArg (φ.f k) (M.α_equivariant p q k h γ τ x y)).trans
        (φ.f_act k _ _),
      fun p q x y t => (congrArg (φ.f _) (M.α_assoc p q 1 x y (S.ι₁ t)).symm).trans
        (φ.f_α (p + q) 1 (p + q + 1) rfl _ (S.ι₁ t)),
      fun p q x y t => (φ.f_α (p + q) 1 (p + q + 1) rfl _ (S.ι₁ t)).symm.trans
        ((congrArg (φ.f _) (α_σ_left M p q x y t)).trans (φ.f_act _ _ _))⟩,
      fun p q m z x r => (congrArg (φ.f _) (M.α_assoc p q m z x r).symm).trans
        (φ.f_α (p + q) m (p + q + m) rfl _ r)⟩,
      fun p m q x r r' => congrArg (φ.f _) (M.α_assoc p m q x r r')⟩
  let ofB (M : S.RightModule) (b : (coextendScalarsRep (𝟙 S) N).obj (Opposite.op M)) : M ⟶ N :=
    ⟨fun p => ⟨fun x => b.1.1.b p 0 p rfl x ι₀S,
      @continuous_slice_left _ _ _ _ _ _ (M.cg p) _ (b.1.1.kcont p 0 p rfl) _⟩,
      fun p => b.1.1.base_left p 0 p rfl _,
      fun p γ x => (congrArg (fun z => b.1.1.b p 0 p rfl (M.act p γ x) z)
        (show S.act 0 1 _ = _ from congrArg (fun e : S.R 0 ≃ₜ S.R 0 => e _)
          (map_one (S.act 0)))).symm.trans ((b.1.1.equivariant p 0 p rfl γ 1 x _).trans
            (congrArg (fun ρ => N.act p ρ _) (permCongr_blockSum_zero_right p γ))),
      fun p m k h x r => by
        subst h
        have lin : ∀ k₂ (h₂ : 0 + m = k₂) (hK : p + k₂ = p + m),
            b.1.1.b p k₂ (p + m) hK x (S.μ 0 m k₂ h₂ ι₀S r) =
              N.α p m (p + m) rfl (b.1.1.b p 0 p rfl x ι₀S) r := by
          intro k₂ h₂; subst h₂; intro _
          exact b.1.2 p 0 m x ι₀S r
        refine (b.2 p m 0 x r ι₀S).trans ?_
        refine (congrArg (fun z => b.1.1.b p m (p + m) _ x z) (S.μ_unit_right m r)).trans ?_
        refine (congrArg (fun z => b.1.1.b p m (p + m) _ x z) (S.μ_unit_left m r)).symm.trans ?_
        exact lin m (Nat.zero_add m) _⟩
  have hl : ∀ M φ, ofB M (toB M φ) = φ := fun M φ =>
    RightModule.Hom.ext (funext fun p => ContinuousMap.ext fun x =>
      congrArg (φ.f p) (M.α_unit p x))
  have hr : ∀ M b, toB M (ofB M b) = b := by
    intro M b
    refine Subtype.ext <| Subtype.ext <| bimorphism_ext fun p q k h x s => ?_
    subst h
    exact (b.2 p q 0 x s ι₀S).trans
      (congrArg (fun z => b.1.1.b p q (p + q) _ x z) (S.μ_unit_right q s))
  have hc : ∀ {M M' : S.RightModule} (g : M ⟶ M') (φ : M' ⟶ N),
      toB M (g ≫ φ) = (coextendScalarsRep (𝟙 S) N).map g.op (toB M' φ) := fun g φ =>
    Subtype.ext <| Subtype.ext <| bimorphism_ext fun p q k h x s =>
      congrArg (φ.f k) (g.f_α p q k h x s)
  exact ⟨{ homEquiv := ⟨toB _, ofB _, hl _, hr _⟩, homEquiv_comp := hc }⟩

/-- Helper instance: `coextendScalarsRep (𝟙 S) N` is representable (by `N`). -/
instance coextendScalarsRep_id_isRepresentable (N : S.RightModule) :
    (coextendScalarsRep (𝟙 S) N).IsRepresentable := by
  obtain ⟨e⟩ := coextendScalarsRep_id_representableBy N
  exact e.isRepresentable

/-- `(𝟙_S)^!N ≅ N`, coextension of scalars along the identity is the identity.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalars_id (N : S.RightModule) : Nonempty (coextendScalars (𝟙 S) N ≅ N) := by
  obtain ⟨e⟩ := coextendScalarsRep_id_representableBy N
  exact ⟨(coextendScalarsRep (𝟙 S) N).representableBy.uniqueUpToIso e⟩

/-- Postcomposition with the identity of `N` is the identity on bimorphisms.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalarsRepMap_id (f : S ⟶ R) (N : S.RightModule) :
    coextendScalarsRepMap f (𝟙 N) = 𝟙 _ := rfl

/-- `f^!(𝟙 N) = 𝟙`.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalarsMap_id (f : S ⟶ R) (N : S.RightModule)
    [(coextendScalarsRep f N).IsRepresentable] : coextendScalarsMap f (𝟙 N) = 𝟙 _ :=
  (coextendScalarsRep f N).representableBy.homEquiv.symm_apply_apply _

/-- The universal bimorphism is natural in `N`: `ev(f^!(g)(φ), r) = g(ev(φ, r))`.
Catalogue: ht-con-coextension-of-scalars. -/
theorem coextendScalarsFunctor_map_universal (f : S ⟶ R)
    [∀ N, (coextendScalarsRep f N).IsRepresentable] {N N' : S.RightModule} (g : N ⟶ N')
    (p q k : ℕ) (h : p + q = k) (x : (coextendScalars f N).M p) (r : R.R q) :
    (coextendScalarsRep f N').reprx.1.1.b p q k h (((coextendScalarsFunctor f).map g).f p x) r =
      g.f k ((coextendScalarsRep f N).reprx.1.1.b p q k h x r) := by
  have H : (coextendScalarsRep f N').map (coextendScalarsMap f g).op
      (coextendScalarsRep f N').reprx =
        (coextendScalarsRepMap f g).app _ (coextendScalarsRep f N).reprx :=
    ((coextendScalarsRep f N').representableBy.homEquiv_comp _ (𝟙 _)).symm.trans
      ((congrArg _ (Category.comp_id _)).trans (Equiv.apply_symm_apply _ _))
  exact congrArg (fun b => b.1.1.b p q k h x r) H

end SymmetricRingSpectrum.ChangeOfRingsSanity

namespace CategoryTheory.ChangeOfRingsSanity

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]
  [(Mon.forget C).IsRightAdjoint]

/-- The free `R`-algebra on the initial object is `R` (`T∗ = R ∧ S^{(0)} = R`).
Catalogue: ht-con-free-algebra-functor-tensor-algebra-construction. -/
theorem freeAlgebra_initial (R : CommMon C) {X : C} (hX : IsInitial X) :
    Nonempty ((Mon.freeAlgebra R).obj X ≅ R.toMon) := by
  have adj := Adjunction.ofIsRightAdjoint (Mon.forget C)
  have h1 : IsInitial ((Mon.tensorAlgebra C).obj X) :=
    IsInitial.ofUniqueHom (fun M => (adj.homEquiv X M).symm (hX.to _))
      fun M m => (adj.homEquiv X M).injective (hX.hom_ext _ _)
  have h2 : IsInitial (Mon.trivial C) := IsInitial.ofUnique _
  exact ⟨(tensorLeft R.toMon).mapIso (h1.uniqueUpToIso h2) ≪≫ ρ_ R.toMon⟩

/-- Agreement: over the unit `R = 𝟙` the free `R`-algebra is the tensor algebra `T(X)` (Schwede's
`TX`, ht-con-tensor-algebra).
Catalogue: ht-con-free-algebra-functor-tensor-algebra-construction. -/
theorem freeAlgebra_trivial (X : C) :
    Nonempty ((Mon.freeAlgebra (CommMon.trivial C)).obj X ≅ (Mon.tensorAlgebra C).obj X) :=
  ⟨λ_ ((Mon.tensorAlgebra C).obj X)⟩

/-- Test, as `R`-algebras: the unit `R → T∗` of the free `R`-algebra on the initial object is an
isomorphism (`T∗ = R ∧ S^{(0)} = R`).
Catalogue: ht-con-free-algebra-functor-tensor-algebra-construction. -/
theorem freeAlgebraAlgObj_unit_isIso (R : CommMon C) {X : C} (hX : IsInitial X) :
    IsIso (Mon.freeAlgebraAlgObj R X).unit := by
  have adj := Adjunction.ofIsRightAdjoint (Mon.forget C)
  have h1 : IsInitial ((Mon.tensorAlgebra C).obj X) :=
    IsInitial.ofUniqueHom (fun M => (adj.homEquiv X M).symm (hX.to _))
      fun M m => (adj.homEquiv X M).injective (hX.hom_ext _ _)
  have h2 : IsInitial (Mon.trivial C) := IsInitial.ofUnique _
  have hη : (h2.uniqueUpToIso h1).hom.hom = MonObj.one :=
    (Category.id_comp _).symm.trans (IsMonHom.one_hom (h2.uniqueUpToIso h1).hom.hom)
  change IsIso ((ρ_ R.X).inv ≫ R.X ◁ MonObj.one)
  rw [← hη]
  exact ((Mon.forget C).mapIso ((ρ_ R.toMon).symm ≪≫
    whiskerLeftIso R.toMon (h2.uniqueUpToIso h1))).isIso_hom

end CategoryTheory.ChangeOfRingsSanity

namespace SSet.SymmetricSpectrum.ChangeOfRingsSanity

/-- Induction over the generators `a·v` of `A[K]`. -/
theorem reducedLinearization_induction {A : Type u} [AddCommGroup A] {K : Type u} {k₀ : K}
    {P : ReducedLinearization A K k₀ → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hof : ∀ a v, P (ReducedLinearization.of A K k₀ a v)) (x : ReducedLinearization A K k₀) :
    P x := by
  obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective x
  induction F using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd _ _ hf hg
  | single v a => exact hof a v

/-- Two biadditive maps `A[K] × B[L] → N` that agree on generators are equal. -/
theorem reducedLinearization_biadd_ext {A B N : Type u} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup N] {K L : Type u} {k₀ : K} {l₀ : L}
    (F G : ReducedLinearization A K k₀ → ReducedLinearization B L l₀ → N)
    (hF₁ : ∀ x x' y, F (x + x') y = F x y + F x' y) (hF₂ : ∀ x y y', F x (y + y') = F x y + F x y')
    (hG₁ : ∀ x x' y, G (x + x') y = G x y + G x' y) (hG₂ : ∀ x y y', G x (y + y') = G x y + G x y')
    (h : ∀ a v b w, F (ReducedLinearization.of A K k₀ a v) (ReducedLinearization.of B L l₀ b w) =
      G (ReducedLinearization.of A K k₀ a v) (ReducedLinearization.of B L l₀ b w))
    (x : ReducedLinearization A K k₀) (y : ReducedLinearization B L l₀) : F x y = G x y := by
  have zF₁ : ∀ y, F 0 y = 0 := fun y => by simpa using hF₁ 0 0 y
  have zG₁ : ∀ y, G 0 y = 0 := fun y => by simpa using hG₁ 0 0 y
  have zF₂ : ∀ x, F x 0 = 0 := fun x => by simpa using hF₂ x 0 0
  have zG₂ : ∀ x, G x 0 = 0 := fun x => by simpa using hG₂ x 0 0
  induction x using reducedLinearization_induction with
  | h0 => rw [zF₁, zG₁]
  | hadd x x' hx hx' => rw [hF₁, hG₁, hx, hx']
  | hof a v =>
    induction y using reducedLinearization_induction with
    | h0 => rw [zF₂, zG₂]
    | hadd y y' hy hy' => rw [hF₂, hG₂, hy, hy']
    | hof b w => exact h a v b w

/-- Bimorphisms of symmetric spectra of simplicial sets with the same `b_{p,q}` are
equal. -/
theorem bimorphism_ext {X Y Z : SSet.SymmetricSpectrum.{u}} {b c : Bimorphism X Y Z}
    (h : ∀ p q k hk, b.b p q k hk = c.b p q k hk) : b = c := by
  cases b; cases c
  congr
  funext p q k hk
  exact h p q k hk

/-- `m_{A,B}` is additive in the second variable: `m(x, -y) = -m(x, y)`.
Catalogue: ht-con-lax-monoidal-structure-on-the-eilenberg-maclane-spectrum-fun. -/
theorem mul_neg_right (L : EilenbergMacLaneLaxMonoidal.{u}) (A B : Type u) [AddCommGroup A]
    [AddCommGroup B] (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : ((eilenbergMacLane A).X p).obj k)
    (y : ((eilenbergMacLane B).X q).obj k) :
    ((L.mul A B).b p q (p + q) rfl).app k ⟨x, -y⟩ =
      -((L.mul A B).b p q (p + q) rfl).app k ⟨x, y⟩ := by
  let g : ((eilenbergMacLane B).X q).obj k →+ ((eilenbergMacLane (A ⊗[ℤ] B)).X (p + q)).obj k :=
    AddMonoidHom.mk' (fun y => ((L.mul A B).b p q (p + q) rfl).app k ⟨x, y⟩)
      (L.mul_add_right A B p q k x)
  exact map_neg g y

/-- Schwede's convention: on generators `m(a·v, b·w) = (a ⊗ b)·(v, w)`, the coordinates of the
first factor first.
Catalogue: ht-con-lax-monoidal-structure-on-the-eilenberg-maclane-spectrum-fun. -/
theorem mul_of_some (L : EilenbergMacLaneLaxMonoidal.{u}) (A B : Type u) [AddCommGroup A]
    [AddCommGroup B] (p q : ℕ) (k : SimplexCategoryᵒᵖ) (a : A) (b : B) (v : OpenCube.{u} p k)
    (w : OpenCube.{u} q k) :
    ((L.mul A B).b p q (p + q) rfl).app k
      ⟨ReducedLinearization.of A _ _ a (.some v), ReducedLinearization.of B _ _ b (.some w)⟩ =
      ReducedLinearization.of (A ⊗[ℤ] B) _ _ (a ⊗ₜ b) (.some (OpenCube.append rfl v w)) :=
  L.mul_of A B p q k a b (.some v) (.some w)

/-- The lax monoidal data of `H` are unique: biadditivity and the values on generators pin every
`m_{A,B}`, and `x ↦ 1·x` pins the unit (characterisation 1).
Catalogue: ht-con-lax-monoidal-structure-on-the-eilenberg-maclane-spectrum-fun. -/
theorem eilenbergMacLaneLaxMonoidal_subsingleton :
    Subsingleton EilenbergMacLaneLaxMonoidal.{u} := by
  refine ⟨fun L L' => ?_⟩
  have hmul : ∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B], L.mul A B = L'.mul A B := by
    intro A B _ _
    refine bimorphism_ext fun p q k hk => ?_
    subst hk
    refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    exact reducedLinearization_biadd_ext
      (fun x y => ((L.mul A B).b p q (p + q) rfl).app j ⟨x, y⟩)
      (fun x y => ((L'.mul A B).b p q (p + q) rfl).app j ⟨x, y⟩)
      (L.mul_add_left A B p q j) (L.mul_add_right A B p q j)
      (L'.mul_add_left A B p q j) (L'.mul_add_right A B p q j)
      (fun a v b w => (L.mul_of A B p q j a b v w).trans (L'.mul_of A B p q j a b v w).symm) x y
  have hunit : L.unit = L'.unit :=
    Hom.ext (funext fun n => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x =>
      (L.unit_of n k x).trans (L'.unit_of n k x).symm))
  cases L; cases L'
  simp only at hunit
  subst hunit
  congr
  funext A B _ _
  exact hmul A B

end SSet.SymmetricSpectrum.ChangeOfRingsSanity

