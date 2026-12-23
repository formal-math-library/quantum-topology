import Canon.AlgebraicGeometry.Shimura.KottwitzTriple
import Canon.Lemmas.ComplementaryLemmas.Shimura.FiniteAdeleComponents
import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionUnits
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Norm.Transitivity

noncomputable section

open CategoryTheory TensorProduct

namespace AlgebraicGroup

/-- `x⁻¹ δ x = δ` iff `x` commutes with `δ`. -/
theorem inv_mul_mul_eq_self_iff_commute {H : Type*} [Group H] (x δ : H) :
    x⁻¹ * δ * x = δ ↔ x * δ = δ * x := by
  constructor
  · intro h
    calc x * δ = x * (x⁻¹ * δ * x) := by rw [h]
      _ = δ * x := by group
  · intro h
    calc x⁻¹ * δ * x = x⁻¹ * (δ * x) := by group
      _ = x⁻¹ * (x * δ) := by rw [h]
      _ = δ := by group

/-- The constant group scheme `S₃` over `ℚ` (every `G(A)` is `S₃`, every map the
identity). -/
abbrev constPerm3 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- Degenerate case: the centralizer of `γ = 1` is all of `G`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem centralizerSubgroup_one {k : Type} [CommRing k] (G : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (A : CommAlgCat.{0} k) (x : G.obj A) : x ∈ centralizerSubgroup G 1 A := by
  rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff, point, map_one, mul_one,
    one_mul]

/-- In the constant group `S₃`, the centralizer of `(0 1)` contains `(0 1)` but not `(1 2)`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem centralizerSubgroup_constPerm3 (A : CommAlgCat.{0} ℚ) :
    (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) ∈
        centralizerSubgroup constPerm3 (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) A ∧
      (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) ∉
        centralizerSubgroup constPerm3 (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) A := by
  constructor
  · rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff]
    rfl
  · intro h
    rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff] at h
    have h0 : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0 =
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun s : Equiv.Perm (Fin 3) => s 0) h
    exact absurd h0 (by decide)

/-- With `σ = id`, the twisted centralizer `{x : x⁻¹ δ σ(x) = δ}` is the centralizer of `δ`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem twistedStabilizer_id {H : Type*} [Group H] (δ : H) :
    twistedStabilizer (MonoidHom.id H) δ = Subgroup.centralizer {δ} := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact inv_mul_mul_eq_self_iff_commute x δ

/-- For `σ = inversion` on `ℤ` (written multiplicatively) and `δ = 1`, `1 ∈ ℤ` is not in the
twisted centralizer (`x⁻¹ δ σ(x) = -2x ≠ 0`), although it commutes with `δ`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem ofAdd_one_not_mem_twistedStabilizer_inv :
    Multiplicative.ofAdd (1 : ℤ) ∉
      twistedStabilizer (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ) 1 := by
  intro h
  change (Multiplicative.ofAdd (1 : ℤ))⁻¹ * 1 * (Multiplicative.ofAdd (1 : ℤ))⁻¹ = 1 at h
  revert h
  decide

/-- With `σ = id` on `L`, `x ∈ I_p(A) = G_{δσ}(A)` iff `x` commutes with `δ_A` in `G(L ⊗ A)`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem mem_twistedCentralizerSubgroup_refl {k L : Type} [CommRing k] [CommRing L] [Algebra k L]
    (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) (δ : G.obj (.of k L)) (A : CommAlgCat.{0} k)
    (x : G.obj (.of k (L ⊗[k] A))) :
    x ∈ twistedCentralizerSubgroup L G AlgEquiv.refl δ A ↔
      x * (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ =
        (G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ * x := by
  have e : CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgEquiv.refl : L ≃ₐ[k] L).toAlgHom
      (AlgHom.id k A)) = 𝟙 (CommAlgCat.of k (L ⊗[k] A)) :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl)
  show x⁻¹ * (G.map (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ *
      (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map
        (AlgEquiv.refl : L ≃ₐ[k] L).toAlgHom (AlgHom.id k A)))).hom x =
      (G.map (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ ↔ _
  rw [e, G.map_id]
  exact inv_mul_mul_eq_self_iff_commute x _

/-- `𝔾_m` is anisotropic modulo its centre (it is commutative), though not anisotropic.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem isAnisotropicModCentre_multiplicativeGroup (k : Type) [CommRing k] :
    IsAnisotropicModCentre (multiplicativeGroup k) := fun _ A _ _ =>
  Commute.all (S := Aˣ) _ _

/-- `GL₂` as a group functor over `k`, `A ↦ GL₂(A)`. -/
def GL2 (k : Type) [CommRing k] : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of (GL (Fin 2) A)
  map f := GrpCat.ofHom (Units.map (f.hom.toRingHom.mapMatrix : Matrix (Fin 2) (Fin 2) _ →+* _))
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- `t ↦ diag(t, 1)`. -/
def diagCocharHom (A : Type) [CommRing A] : Aˣ →* GL (Fin 2) A where
  toFun t := ⟨Matrix.diagonal ![(t : A), 1], Matrix.diagonal ![((t⁻¹ : Aˣ) : A), 1],
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; fin_cases i <;> simp⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The cocharacter `t ↦ diag(t, 1)` of `GL₂`. -/
def diagCochar (k : Type) [CommRing k] : multiplicativeGroup k ⟶ GL2 k where
  app A := GrpCat.ofHom (diagCocharHom A)
  naturality A B f := GrpCat.hom_ext (MonoidHom.ext fun t => Units.ext (Matrix.ext fun i j => by
    change Matrix.diagonal ![f.hom ((show Aˣ from t) : A), 1] i j =
      f.hom (Matrix.diagonal ![((show Aˣ from t) : A), 1] i j)
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]))

/-- The permutation matrix `[[0, 1], [1, 0]] ∈ GL₂(ℝ)`. -/
def swapGL : GL (Fin 2) ℝ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- `GL₂` over `ℝ` is not anisotropic modulo its centre: the cocharacter `t ↦ diag(t, 1)` does
not commute with `[[0, 1], [1, 0]]` at `t = 2`.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
theorem not_isAnisotropicModCentre_GL2 : ¬ IsAnisotropicModCentre (GL2 ℝ) := by
  intro h
  have := congrArg (fun u : GL (Fin 2) ℝ => u.1 0 1)
    (h (diagCochar ℝ) (.of ℝ ℝ) (Units.mk0 (2 : ℝ) two_ne_zero) swapGL).eq
  change ((diagCocharHom ℝ (Units.mk0 2 two_ne_zero) * swapGL : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
    ((swapGL * diagCocharHom ℝ (Units.mk0 2 two_ne_zero) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) 0 1 at this
  simp [diagCocharHom, swapGL, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- A commutative group is not isomorphic to a group with two non-commuting elements. -/
theorem false_of_mulEquiv_of_commute {A B : Type*} [Group A] [Group B] (F : A ≃* B)
    (hA : ∀ a b : A, a * b = b * a) (u v : B) (huv : u * v ≠ v * u) : False :=
  huv (by
    simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg F (hA (F.symm u) (F.symm v)))

/-- The constant group scheme `C₂ = S₂` over `ℚ`. -/
abbrev constPerm2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of (Equiv.Perm (Fin 2)))

/-- There is no inner twisting over `ℚ̄` between the constant groups `C₂` and `S₃`: it would
identify `C₂` (commutative) with `S₃` at the `ℚ̄`-point.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem not_nonempty_innerTwist_constPerm2_constPerm3 :
    ¬ Nonempty (InnerTwist ℚ (AlgebraicClosure ℚ) constPerm2 constPerm3) := by
  rintro ⟨a⟩
  exact false_of_mulEquiv_of_commute (A := Equiv.Perm (Fin 2)) (B := Equiv.Perm (Fin 3))
    (a.iso.app (.of _ (AlgebraicClosure ℚ))).groupIsoToMulEquiv (by decide)
    (Equiv.swap 0 1) (Equiv.swap 1 2) (by decide)

/-- The identity inner twisting of `H` by itself (trivial cocycle). -/
def innerTwistRefl (k Ω : Type) [CommRing k] [CommRing Ω] [Algebra k Ω]
    (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) : InnerTwist k Ω H H where
  iso := Iso.refl _
  isInner τ := ⟨1, fun x => by
    have e : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
    show (H.map (galoisHom k Ω τ)).hom ((H.map (galoisHom k Ω τ.symm)).hom x) = 1 * x * 1⁻¹
    rw [one_mul, inv_one, mul_one, ← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, e,
      H.map_id]
    all_goals rfl⟩

/-- Conjugation by `c` as an isomorphism `S ≃* T` of subgroups. -/
def subgroupConj {H : Type*} [Group H] (c : H) (S T : Subgroup H)
    (hST : ∀ x ∈ S, c * x * c⁻¹ ∈ T) (hTS : ∀ y ∈ T, c⁻¹ * y * c ∈ S) : S ≃* T where
  toFun x := ⟨c * x * c⁻¹, hST x x.2⟩
  invFun y := ⟨c⁻¹ * y * c, hTS y y.2⟩
  left_inv x := Subtype.ext (show c⁻¹ * (c * x.1 * c⁻¹) * c = x.1 by group)
  right_inv y := Subtype.ext (show c * (c⁻¹ * y.1 * c) * c⁻¹ = y.1 by group)
  map_mul' x y := Subtype.ext
    (show c * (x.1 * y.1) * c⁻¹ = c * x.1 * c⁻¹ * (c * y.1 * c⁻¹) by group)

/-- Degenerate case: the identity is an inner twisting of any `H` by itself.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem nonempty_innerTwist_self (k Ω : Type) [CommRing k] [CommRing Ω] [Algebra k Ω]
    (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) : Nonempty (InnerTwist k Ω H H) := by
  refine ⟨⟨Iso.refl _, fun τ => ⟨1, fun x => ?_⟩⟩⟩
  have e : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
    CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
  show (H.map (galoisHom k Ω τ)).hom ((H.map (galoisHom k Ω τ.symm)).hom x) = 1 * x * 1⁻¹
  rw [one_mul, inv_one, mul_one, ← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, e,
    H.map_id]
  all_goals rfl

end AlgebraicGroup

namespace KottwitzTriple

open AlgebraicGroup

variable (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (p : ℕ) [Fact p.Prime]
  (L : Type) [CommRing L] [Algebra ℚ_[p] L] (σ : L ≃ₐ[ℚ_[p]] L) (γ₀ : G.obj (.of ℚ ℚ))
  (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
  (δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L))

/-- A system `(I, a, (j_ℓ))` witnesses condition (*).
Catalogue: nt-def-condition-on-a-kottwitz-triple. -/
theorem conditionStar_of_innerTwistingSystem (S : InnerTwistingSystem G p L σ γ₀ γ δ) :
    ConditionStar G p L σ γ₀ γ δ := by
  refine ⟨S.I, ⟨S.a⟩, ?_, ⟨S.jp⟩, S.anisotropic⟩
  intro ℓ _ hℓ
  exact ⟨S.j ℓ hℓ⟩

/-- Every triple is equivalent to itself.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem equivalent_refl : Equivalent G p L σ γ₀ γ₀ γ γ δ δ := by
  refine ⟨⟨1, by simp⟩, ?_, ⟨1, by simp⟩⟩
  intro ℓ _ hℓ
  exact ⟨1, by simp⟩

/-- `δ` is `σ`-conjugate to `σ(δ)` (by `c = δ`), so `(γ₀; γ, δ) ∼ (γ₀; γ, σ(δ))`.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem equivalent_sigma : Equivalent G p L σ γ₀ γ₀ γ γ δ
    (((restrictScalars ℚ ℚ_[p] ⋙ G).map (CommAlgCat.ofHom σ.toAlgHom)).hom δ) := by
  refine ⟨⟨1, by simp⟩, ?_, ⟨δ, by simp⟩⟩
  intro ℓ _ hℓ
  exact ⟨1, by simp⟩

/-- Every system is isomorphic to itself (`φ = id`, `g = 1`).
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem nonempty_innerTwistingSystem_iso_refl (S : InnerTwistingSystem G p L σ γ₀ γ δ) :
    Nonempty (S.Iso S) :=
  ⟨⟨Iso.refl _, ⟨1, fun x => by simp⟩, fun ℓ _ hℓ => by simp, by simp⟩⟩

/-- The trivial group functor over `ℚ`. -/
abbrev trivG : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const (CommAlgCat.{0} ℚ)).obj (GrpCat.of PUnit)

/-- Any two group functors with subsingleton values are isomorphic. -/
def isoOfSubsingleton {C : Type*} [Category C] (F F' : C ⥤ GrpCat.{0})
    (h : ∀ X, Subsingleton (F.obj X : Type)) (h' : ∀ X, Subsingleton (F'.obj X : Type)) :
    F ≅ F' :=
  NatIso.ofComponents
    (fun X =>
      { hom := GrpCat.ofHom 1
        inv := GrpCat.ofHom 1
        hom_inv_id := GrpCat.ext fun _ => (h X).elim _ _
        inv_hom_id := GrpCat.ext fun _ => (h' X).elim _ _ })
    (fun _ => GrpCat.ext fun _ => (h' _).elim _ _)

/-- Degenerate case: for the trivial group every triple satisfies condition (*).
Catalogue: nt-def-condition-on-a-kottwitz-triple. -/
theorem conditionStar_trivial (γ₀ : trivG.obj (.of ℚ ℚ))
    (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
      (restrictScalars ℚ ℚ_[ℓ] ⋙ trivG).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (δ : (restrictScalars ℚ ℚ_[p] ⋙ trivG).obj (.of ℚ_[p] L)) :
    ConditionStar trivG p L σ γ₀ γ δ :=
  ⟨trivG,
    ⟨isoOfSubsingleton _ _
        (fun _ => ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩)
        (fun _ => ⟨fun a b => Subsingleton.elim (α := PUnit) a b⟩),
      fun _ => ⟨1, fun _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩⟩,
    fun _ _ _ => ⟨isoOfSubsingleton _ _
      (fun _ => ⟨fun a b => Subsingleton.elim (α := PUnit) a b⟩)
      (fun _ => ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩)⟩,
    ⟨isoOfSubsingleton _ _
      (fun _ => ⟨fun a b => Subsingleton.elim (α := PUnit) a b⟩)
      (fun _ => ⟨fun _ _ => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩)⟩,
    fun _ _ _ _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- Condition (*) fails for the constant group `S₃` at `p = 2`, `γ₀ = (0 1)`, `γ(ℓ) = 1`,
`δ = 1`: an inner form `I` of `I_0 = ⟨(0 1)⟩` has `I(ℚ̄_3) ≅ I_0(ℚ̄_3)` commutative, while
`I_{ℚ_3} ≅ I_3 = S₃` makes `I(ℚ̄_3)` non-commutative.
Catalogue: nt-def-condition-on-a-kottwitz-triple. -/
theorem not_conditionStar_constPerm3 :
    ¬ ConditionStar constPerm3 2 ℚ_[2] AlgEquiv.refl (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3))
      (fun _ _ _ => (1 : Equiv.Perm (Fin 3))) (1 : Equiv.Perm (Fin 3)) := by
  rintro ⟨I, ⟨a⟩, hℓ, -, -⟩
  obtain ⟨j⟩ := hℓ 3 (by decide)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let _ := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[3]).toRingHom.toAlgebra
  let X₁ := (restrictScalars ℚ (AlgebraicClosure ℚ)).obj (.of _ (AlgebraicClosure ℚ_[3]))
  let X₂ := (restrictScalars ℚ ℚ_[3]).obj (.of ℚ_[3] (AlgebraicClosure ℚ_[3]))
  let e : X₁ ≅ X₂ :=
    { hom := ConcreteCategory.ofHom (C := CommAlgCat.{0} ℚ) (X := X₁) (Y := X₂)
        (@RingHom.toRatAlgHom X₁ X₂ _ _ X₁.algebra X₂.algebra (RingHom.id X₁))
      inv := ConcreteCategory.ofHom (C := CommAlgCat.{0} ℚ) (X := X₂) (Y := X₁)
        (@RingHom.toRatAlgHom X₂ X₁ _ _ X₂.algebra X₁.algebra (RingHom.id X₂))
      hom_inv_id := rfl
      inv_hom_id := rfl }
  have key₀ : ∀ x y : Equiv.Perm (Fin 3), x * Equiv.swap 0 1 = Equiv.swap 0 1 * x →
      y * Equiv.swap 0 1 = Equiv.swap 0 1 * y → x * y = y * x := by decide
  have key : ∀ x y : Equiv.Perm (Fin 3), x ∈ Subgroup.centralizer {Equiv.swap 0 1} →
      y ∈ Subgroup.centralizer {Equiv.swap 0 1} → x * y = y * x := fun x y hx hy =>
    key₀ x y (Subgroup.mem_centralizer_singleton_iff.1 hx)
      (Subgroup.mem_centralizer_singleton_iff.1 hy)
  refine false_of_mulEquiv_of_commute
    (a.iso.app (.of _ (AlgebraicClosure ℚ_[3])) ≪≫ I.mapIso e ≪≫
      j.app (.of ℚ_[3] (AlgebraicClosure ℚ_[3]))).groupIsoToMulEquiv
    (fun x y => Subtype.ext (key x.1 y.1 x.2 y.2))
    ⟨Equiv.swap 0 1, Subgroup.mem_centralizer_singleton_iff.2 (by simp [point])⟩
    ⟨Equiv.swap 1 2, Subgroup.mem_centralizer_singleton_iff.2 (by simp [point])⟩ ?_
  intro h
  have h' : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 := congrArg Subtype.val h
  exact absurd h' (by decide)

/-- `(1; 1, 1) ≁ (1; 1, (0 1))` for the constant group `S₃` (`p = 2`, `σ = id`): `δ' = (0 1)` is
not `σ`-conjugate to `δ = 1`, since `σ` acts trivially on a constant group.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem not_equivalent_constPerm3_delta :
    ¬ Equivalent constPerm3 2 ℚ_[2] AlgEquiv.refl 1 1 (fun _ _ _ => 1) (fun _ _ _ => 1) 1
      (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) := by
  rintro ⟨-, -, c, hc⟩
  have h' : _ = c⁻¹ * 1 * c := hc
  rw [mul_one, inv_mul_cancel] at h'
  exact absurd h' (by decide : ¬ ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1))

/-- `(1; 1, 1) ≁ ((0 1); 1, 1)` for the constant group `S₃`: `(0 1)` is not conjugate to `1` over
`ℚ̄` either.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem not_equivalent_constPerm3_gamma :
    ¬ Equivalent constPerm3 2 ℚ_[2] AlgEquiv.refl 1 (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3))
      (fun _ _ _ => 1) (fun _ _ _ => 1) 1 1 := by
  rintro ⟨⟨(g : Equiv.Perm (Fin 3)), hg⟩, -⟩
  have h' : Equiv.swap 0 1 = g * 1 * g⁻¹ := hg
  rw [mul_one, mul_inv_cancel] at h'
  exact absurd h' (by decide)

/-- Conjugation in `G(ℚ)` gives an equivalent triple.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem equivalent_conj (g : G.obj (.of ℚ ℚ)) : Equivalent G p L σ γ₀ (g * γ₀ * g⁻¹) γ γ δ δ := by
  refine ⟨⟨point G _ g, by simp [point]⟩, ?_, ⟨1, by simp⟩⟩
  intro ℓ _ hℓ
  exact ⟨1, by simp⟩

/-- `SL₂` as a group functor over `k`, `A ↦ SL₂(A)`. -/
def SL2 (k : Type) [CommRing k] : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := GrpCat.of (Matrix.SpecialLinearGroup (Fin 2) A)
  map f := GrpCat.ofHom (Matrix.SpecialLinearGroup.map f.hom.toRingHom)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- `3` is not a norm from `ℚ(i)`. -/
theorem sq_add_sq_ne_three (a b : ℚ) : a ^ 2 + b ^ 2 ≠ 3 := by
  intro h
  have h1 : (a.num * b.den) ^ 2 + (b.num * a.den) ^ 2 = 3 * ((a.den * b.den : ℕ) : ℤ) ^ 2 := by
    have ha : (a.den : ℚ) ≠ 0 := mod_cast a.den_ne_zero
    have hb : (b.den : ℚ) ≠ 0 := mod_cast b.den_ne_zero
    rw [← a.num_div_den, ← b.num_div_den] at h
    field_simp at h
    have h2 : ((a.num * b.den : ℤ) : ℚ) ^ 2 + ((b.num * a.den : ℤ) : ℚ) ^ 2 =
        3 * (((a.den * b.den : ℕ) : ℤ) : ℚ) ^ 2 := by
      push_cast
      linear_combination h
    exact_mod_cast h2
  have h3 : 3 * (a.den * b.den) ^ 2 =
      (a.num * b.den).natAbs ^ 2 + (b.num * a.den).natAbs ^ 2 := by
    zify
    simp only [sq_abs]
    exact_mod_cast h1.symm
  have hn : (a.den * b.den) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero a.den_ne_zero b.den_ne_zero)
  have h4 := Nat.eq_sq_add_sq_iff.1 ⟨_, _, h3⟩ 3
    (Nat.mem_primeFactors.2 ⟨Nat.prime_three, dvd_mul_right _ _, by positivity⟩) rfl
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValNat.mul (by norm_num) hn, padicValNat_self, padicValNat.pow] at h4
  exact absurd h4 (by simp [parity_simps])

/-- The elements `[[0, 1], [-1, 0]]` and `[[0, 3], [-1/3, 0]]` of `SL₂(ℚ)`. -/
def turn (a : ℚ) (ha : a ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![0, a; -a⁻¹, 0], by simp [Matrix.det_fin_two, ha]⟩

/-- Stable conjugacy is coarser than conjugacy over `ℚ`: in `SL₂(ℚ)` the elements
`γ₀ = [[0, 1], [-1, 0]]` and `γ₀' = [[0, 3], [-1/3, 0]]` are not conjugate, as `3` is not a norm
from `ℚ(i)`, but `(γ₀; γ, δ) ∼ (γ₀'; γ, δ)`.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
theorem equivalent_turn_and_not_conj
    (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
      (restrictScalars ℚ ℚ_[ℓ] ⋙ SL2 ℚ).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (δ : (restrictScalars ℚ ℚ_[p] ⋙ SL2 ℚ).obj (.of ℚ_[p] L)) :
    Equivalent (SL2 ℚ) p L σ (turn 1 one_ne_zero) (turn 3 three_ne_zero) γ γ δ δ ∧
      ∀ g, turn 3 three_ne_zero ≠ g * turn 1 one_ne_zero * g⁻¹ := by
  refine ⟨⟨?_, fun ℓ _ hℓ => ⟨1, by simp⟩, ⟨1, by simp⟩⟩, fun g h => ?_⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (3 : AlgebraicClosure ℚ) two_pos
    have h0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr
    have h3 : r⁻¹ * r⁻¹ = (3 : AlgebraicClosure ℚ)⁻¹ := by rw [← hr, pow_two, mul_inv]
    have h4 : r * r = 3 := by rw [← pow_two, hr]
    let g : Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure ℚ) :=
      ⟨!![r, 0; 0, r⁻¹], by simp [Matrix.det_fin_two, h0]⟩
    have key : (!![0, 3; -3⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℚ).map
          (algebraMap ℚ (AlgebraicClosure ℚ)) =
        !![r, 0; 0, r⁻¹] * (!![0, 1; -1⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℚ).map
          (algebraMap ℚ (AlgebraicClosure ℚ)) * (!![r, 0; 0, r⁻¹]).adjugate := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.adjugate_fin_two, h3, h4]
    exact ⟨g, Subtype.ext key⟩
  · have h1 : (!![0, 3; -3⁻¹, 0] : Matrix (Fin 2) (Fin 2) ℚ) =
      g.1 * !![0, 1; -1⁻¹, 0] * g.1.adjugate := congrArg Subtype.val h
    have h2 := congrFun (congrFun h1 0) 1
    refine sq_add_sq_ne_three (g.1 0 0) (g.1 0 1) ?_
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] at h2
    rw [h2]; ring

/-- Conjugation by `(0 2)` maps the centralizer of `(0 1)` in `S₃` onto the centralizer
of `(1 2)`, and back. -/
theorem perm3_conj_centralizer :
    (∀ x : Equiv.Perm (Fin 3), x * Equiv.swap 0 1 = Equiv.swap 0 1 * x →
      Equiv.swap 0 2 * x * (Equiv.swap 0 2)⁻¹ * Equiv.swap 1 2 =
        Equiv.swap 1 2 * (Equiv.swap 0 2 * x * (Equiv.swap 0 2)⁻¹)) ∧
    (∀ y : Equiv.Perm (Fin 3), y * Equiv.swap 1 2 = Equiv.swap 1 2 * y →
      (Equiv.swap 0 2)⁻¹ * y * Equiv.swap 0 2 * Equiv.swap 0 1 =
        Equiv.swap 0 1 * ((Equiv.swap 0 2)⁻¹ * y * Equiv.swap 0 2)) := by
  decide

/-- `j_ℓ = ad (0 2) : I_{ℚ_ℓ} ≅ I_ℓ` for `I = I_0 = ⟨(0 1)⟩ ⊆ S₃` and `γ(ℓ) = (1 2)`. -/
def constPerm3J (ℓ : ℕ) [Fact ℓ.Prime] :
    restrictScalars ℚ ℚ_[ℓ] ⋙ centralizer constPerm3 (Equiv.swap (0 : Fin 3) 1) ≅
      centralizer (restrictScalars ℚ ℚ_[ℓ] ⋙ constPerm3) (Equiv.swap (1 : Fin 3) 2) :=
  NatIso.ofComponents
    (fun A => MulEquiv.toGrpIso (subgroupConj (Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3))
      (centralizerSubgroup constPerm3 (Equiv.swap (0 : Fin 3) 1) ((restrictScalars ℚ ℚ_[ℓ]).obj A))
      (centralizerSubgroup (restrictScalars ℚ ℚ_[ℓ] ⋙ constPerm3) (Equiv.swap (1 : Fin 3) 2) A)
      (fun x hx => Subgroup.mem_centralizer_singleton_iff.2
        (perm3_conj_centralizer.1 x (Subgroup.mem_centralizer_singleton_iff.1 hx)))
      (fun y hy => Subgroup.mem_centralizer_singleton_iff.2
        (perm3_conj_centralizer.2 y (Subgroup.mem_centralizer_singleton_iff.1 hy)))))
    fun _ => GrpCat.ext fun _ => rfl

/-- `j_p = ad (0 2) : I_{ℚ_2} ≅ I_p = G_{δσ}` for `δ = (1 2)`, `L = ℚ_2`, `σ = id`. -/
def constPerm3Jp :
    restrictScalars ℚ ℚ_[2] ⋙ centralizer constPerm3 (Equiv.swap (0 : Fin 3) 1) ≅
      twistedCentralizer ℚ_[2] (restrictScalars ℚ ℚ_[2] ⋙ constPerm3) AlgEquiv.refl
        (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) :=
  NatIso.ofComponents
    (fun A => MulEquiv.toGrpIso (subgroupConj (Equiv.swap (0 : Fin 3) 2 : Equiv.Perm (Fin 3))
      (centralizerSubgroup constPerm3 (Equiv.swap (0 : Fin 3) 1) ((restrictScalars ℚ ℚ_[2]).obj A))
      (twistedCentralizerSubgroup ℚ_[2] (restrictScalars ℚ ℚ_[2] ⋙ constPerm3) AlgEquiv.refl
        (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) A)
      (fun x hx => (inv_mul_mul_eq_self_iff_commute _ _).2
        (perm3_conj_centralizer.1 x (Subgroup.mem_centralizer_singleton_iff.1 hx)))
      (fun y hy => Subgroup.mem_centralizer_singleton_iff.2
        (perm3_conj_centralizer.2 y ((inv_mul_mul_eq_self_iff_commute _ _).1 hy)))))
    fun _ => GrpCat.ext fun _ => rfl

/-- The constant-`S₃` triple `((0 1); (1 2), (1 2))` satisfies condition (*).
Catalogue: nt-def-condition-on-a-kottwitz-triple. -/
theorem conditionStar_constPerm3 :
    ConditionStar constPerm3 2 ℚ_[2] AlgEquiv.refl (Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3))
      (fun _ _ _ => (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)))
      (Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) :=
  ⟨centralizer constPerm3 (Equiv.swap (0 : Fin 3) 1), nonempty_innerTwist_self _ _ _,
    fun ℓ _ _ => ⟨constPerm3J ℓ⟩, ⟨constPerm3Jp⟩, fun _ _ _ y => by
      have key : ∀ x y : Equiv.Perm (Fin 3), x * Equiv.swap 0 1 = Equiv.swap 0 1 * x →
          y * Equiv.swap 0 1 = Equiv.swap 0 1 * y → x * y = y * x := by decide
      exact Subtype.ext (key _ _ (Subgroup.mem_centralizer_singleton_iff.1 (Subtype.property _))
        (Subgroup.mem_centralizer_singleton_iff.1 y.2))⟩

end KottwitzTriple

namespace KottwitzTriple.Prep

open AlgebraicGroup

/-- A square root of `-1` in `ℚ̄`. -/
def sqrtNegOne : AlgebraicClosure ℚ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) two_pos)

/-- The unipotent matrix `[[1, i], [0, 1]] ∈ GL₂(ℚ̄)`, `i² = -1`; it is not a `ℚ`-point. -/
def unipotentI : GL (Fin 2) (AlgebraicClosure ℚ) where
  val := !![1, sqrtNegOne; 0, 1]
  inv := !![1, -sqrtNegOne; 0, 1]
  val_inv := by simp [Matrix.one_fin_two]
  inv_val := by simp [Matrix.one_fin_two]

theorem inv_map_hom_apply {C : Type*} [Category C] {F F' : C ⥤ GrpCat.{0}} (φ : F ≅ F')
    {A B : C} (f : A ⟶ B) (y : F.obj A) :
    (φ.inv.app B).hom ((F'.map f).hom ((φ.hom.app A).hom y)) = (F.map f).hom y := by
  change (φ.hom.app A ≫ F'.map f ≫ φ.inv.app B).hom y = _
  rw [← φ.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]

theorem hom_inv_app_apply {C : Type*} [Category C] {F F' : C ⥤ GrpCat.{0}} (φ : F ≅ F') (X : C)
    (y : F'.obj X) : (φ.hom.app X).hom ((φ.inv.app X).hom y) = y := by
  change (φ.inv.app X ≫ φ.hom.app X).hom y = y
  rw [Iso.inv_hom_id_app]
  rfl

/-- The inversion `x ↦ x⁻¹` of a commutative group functor, as an automorphism. -/
def invIso {k : Type} [CommRing k] (H : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (hH : ∀ A (x y : H.obj A), Commute x y) : H ≅ H :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    { toFun := fun x => x⁻¹
      invFun := fun x => x⁻¹
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y => by rw [mul_inv_rev, (hH A y⁻¹ x⁻¹).eq] }) fun f => by
    ext x
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, MulEquiv.toGrpIso_hom, GrpCat.hom_ofHom,
      MulEquiv.coe_toMonoidHom, MulEquiv.coe_mk, Equiv.coe_fn_mk, map_inv]

section Conj

variable {k : Type} [CommRing k] {Ω : Type} [CommRing Ω] [Algebra k Ω]
  (H : CommAlgCat.{0} k ⥤ GrpCat.{0})

/-- The image in `H(A)` of an `Ω`-point `g ∈ H(Ω)`, for an `Ω`-algebra `A`. -/
def pointOver (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) (A : CommAlgCat.{0} Ω) :
    H.obj ((restrictScalars k Ω).obj A) :=
  (H.map ((restrictScalars k Ω).map (CommAlgCat.ofHom (Algebra.ofId Ω A)))).hom g

theorem map_pointOver (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω)))
    {A B : CommAlgCat.{0} Ω} (f : A ⟶ B) :
    (H.map ((restrictScalars k Ω).map f)).hom (pointOver H g A) = pointOver H g B := by
  simp only [pointOver]
  rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, ← Functor.map_comp]
  exact congrArg (fun φ => (H.map ((restrictScalars k Ω).map φ)).hom g)
    (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- Conjugation by an `Ω`-point `g ∈ H(Ω)`, as an automorphism of `H_Ω`. -/
def conjIso (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) :
    restrictScalars k Ω ⋙ H ≅ restrictScalars k Ω ⋙ H :=
  NatIso.ofComponents (fun A => (MulAut.conj (pointOver H g A)).toGrpIso) fun {A B} f => by
    ext x
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply, MulEquiv.toGrpIso_hom, GrpCat.hom_ofHom,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
    exact congrArg (fun y => y * _ * y⁻¹) (map_pointOver H g f).symm

variable (k Ω) in
/-- The inner twisting `H → H` over `Ω` given by conjugation by `g ∈ H(Ω)`; its cocycle
`τ ↦ g⁻¹ τ(g)` is non-trivial as soon as `g` is not fixed by `Aut(Ω/k)`. -/
def conjTwist (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) : InnerTwist k Ω H H where
  iso := conjIso H g
  isInner τ := by
    refine ⟨(pointOver H g (.of Ω Ω))⁻¹ * (H.map (galoisHom k Ω τ)).hom (pointOver H g (.of Ω Ω)),
      fun x => ?_⟩
    have e : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
    have hx : (H.map (galoisHom k Ω τ)).hom ((H.map (galoisHom k Ω τ.symm)).hom x) = x := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← H.map_comp, e, H.map_id]; rfl
    change (pointOver H g (.of Ω Ω))⁻¹ * (H.map (galoisHom k Ω τ)).hom
      (pointOver H g (.of Ω Ω) * (H.map (galoisHom k Ω τ.symm)).hom x *
        (pointOver H g (.of Ω Ω))⁻¹) * pointOver H g (.of Ω Ω) = _
    rw [map_mul, map_mul, map_inv, hx]
    group

end Conj

/-- The inner twisting `GL₂ → GL₂` over `ℚ̄` given by conjugation by the non-rational unipotent
`[[1, i], [0, 1]]`; its cocycle is `τ ↦ [[1, τ(i) - i], [0, 1]]`, non-trivial at complex
conjugation.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
def innerTwistGL2 :
    InnerTwist ℚ (AlgebraicClosure ℚ) (AlgebraicGroup.GL2 ℚ) (AlgebraicGroup.GL2 ℚ) :=
  conjTwist ℚ (AlgebraicClosure ℚ) (AlgebraicGroup.GL2 ℚ) unipotentI

section Helpers

variable {k : Type} [CommRing k]

/-- A subgroup functor containing every point is isomorphic to the ambient functor. -/
def subgroupFunctorIsoOfMem (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) (S : ∀ A, Subgroup (H.obj A))
    (hS : ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (x : H.obj A), x ∈ S A → (H.map f).hom x ∈ S B)
    (h : ∀ A (x : H.obj A), x ∈ S A) : subgroupFunctor H S hS ≅ H :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    { toFun := fun x => x.1
      invFun := fun x => ⟨x, h A x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }) fun _ => rfl

/-- The centralizer of any point of a commutative group functor is the whole functor. -/
def centralizerIsoSelf (H : CommAlgCat.{0} k ⥤ GrpCat.{0})
    (hH : ∀ A (x y : H.obj A), Commute x y) (γ : H.obj (.of k k)) : centralizer H γ ≅ H :=
  have h : ∀ A (x : H.obj A), x ∈ centralizerSubgroup H γ A := fun A x => by
    rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff]
    exact (hH A x _).eq
  subgroupFunctorIsoOfMem H _ (fun _ _ _ => h _ _) h

variable (k) (Ω : Type) [CommRing Ω] [Algebra k Ω]

/-- An isomorphism `H₀ ≅ H` over `k` is an inner twisting over `Ω` (with trivial cocycle). -/
def innerTwistOfIso {H₀ H : CommAlgCat.{0} k ⥤ GrpCat.{0}} (e : H₀ ≅ H) :
    InnerTwist k Ω H₀ H where
  iso := Functor.isoWhiskerLeft _ e
  isInner τ := ⟨1, fun x => by
    have e' : galoisHom k Ω τ.symm ≫ galoisHom k Ω τ = 𝟙 _ :=
      CommAlgCat.hom_ext (AlgHom.ext fun z => τ.apply_symm_apply z)
    have n := congrArg (fun φ => φ.hom ((H₀.map (galoisHom k Ω τ.symm)).hom x))
      (e.hom.naturality (galoisHom k Ω τ))
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at n
    change (e.inv.app _).hom ((H.map (galoisHom k Ω τ)).hom ((e.hom.app _).hom
      ((H₀.map (galoisHom k Ω τ.symm)).hom x))) = _
    rw [← n, ← MonoidHom.comp_apply (H₀.map _).hom, ← GrpCat.hom_comp, ← H₀.map_comp, e',
      H₀.map_id, one_mul, inv_one, mul_one, ← MonoidHom.comp_apply, ← GrpCat.hom_comp,
      e.hom_inv_id_app]
    rfl⟩

end Helpers

/-- `𝔾_m` over `ℚ`. -/
abbrev Gm : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} := multiplicativeGroup ℚ

theorem commute_comp_Gm {K : Type} [CommRing K] [Algebra ℚ K] (A : CommAlgCat.{0} K)
    (x y : (restrictScalars ℚ K ⋙ Gm).obj A) : Commute x y :=
  Commute.all (S := ((restrictScalars ℚ K).obj A)ˣ) x y

/-- `𝔾_m` is the affine group scheme with coordinate ring `k[ℤ]`. -/
def gmCorepresentableBy (k : Type) [CommRing k] :
    (multiplicativeGroup k ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))) where
  homEquiv {A} := ((ConcreteCategory.homEquiv (C := CommAlgCat.{0} k)).trans
    (MonoidAlgebra.lift k A (Multiplicative ℤ)).symm).trans
      (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans (zpowersHom Aˣ).symm)
  homEquiv_comp _ _ := Units.ext rfl

/-- If `k` is the fixed field of `σ`, then `A` is the ring of fixed points of `σ` in `L ⊗ A`. -/
theorem exists_one_tmul_eq {k L A : Type*} [Field k] [CommRing L] [Algebra k L] [CommRing A]
    [Algebra k A] (σ : L ≃ₐ[k] L) (hσ : ∀ l, σ l = l → ∃ c, algebraMap k L c = l) (x : L ⊗[k] A)
    (hx : Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A) x = x) : ∃ a, 1 ⊗ₜ a = x := by
  have h : (σ.toLinearMap - LinearMap.id).rTensor A x = 0 := by
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, LinearMap.rTensor_id_apply, sub_eq_zero]
    exact hx
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact A
    (LinearMap.exact_subtype_ker_map (σ.toLinearMap - LinearMap.id)) x).1 h
  clear hx h
  induction y with
  | zero => exact ⟨0, by simp⟩
  | tmul l a =>
    obtain ⟨c, hc⟩ := hσ l (sub_eq_zero.1 l.2)
    exact ⟨c • a, by simp [← hc, Algebra.algebraMap_eq_smul_one, smul_tmul]⟩
  | add y z hy hz =>
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro hy hz
    exact ⟨a + b, by rw [tmul_add, ha, hb, map_add]⟩

section MultiplicativeGroup

variable {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L] (σ : L ≃ₐ[ℚ_[p]] L)

/-- For `𝔾_m` the group `I_p = G_{δσ}` is the group of fixed points of `σ` in `(L ⊗ A)ˣ`. -/
theorem mem_twistedCentralizer_gm (δ : Lˣ) (A : CommAlgCat.{0} ℚ_[p]) (x : (L ⊗[ℚ_[p]] A)ˣ) :
    (x : (tensorLeft ℚ_[p] L ⋙ restrictScalars ℚ ℚ_[p] ⋙ Gm).obj A) ∈
        twistedCentralizerSubgroup L (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ A ↔
      Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℚ_[p] A) x = (x : L ⊗[ℚ_[p]] A) := by
  let d : (L ⊗[ℚ_[p]] A)ˣ :=
    Units.map (Algebra.TensorProduct.includeLeft : L →ₐ[ℚ_[p]] L ⊗[ℚ_[p]] A) δ
  let s : (L ⊗[ℚ_[p]] A)ˣ := Units.map (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id ℚ_[p] A)) x
  change x⁻¹ * d * s = d ↔ (s : L ⊗[ℚ_[p]] A) = x
  rw [Units.val_inj, mul_assoc, mul_comm d, ← mul_assoc, mul_eq_right, inv_mul_eq_one, eq_comm]

theorem bijective_includeRight_gm (hσ : ∀ l, σ l = l → ∃ c, algebraMap ℚ_[p] L c = l) (δ : Lˣ)
    (A : CommAlgCat.{0} ℚ_[p]) : Function.Bijective
      ((Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ_[p]] L ⊗[ℚ_[p]] A) :
        Aˣ →* (L ⊗[ℚ_[p]] A)ˣ).codRestrict
          (twistedCentralizerSubgroup L (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ A)
          fun a => (mem_twistedCentralizer_gm σ δ A _).2 (by simp)) := by
  have hi : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[ℚ_[p]] L ⊗[ℚ_[p]] A) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap ℚ_[p] L).injective
  refine ⟨fun a b h => Units.ext (hi (congrArg (fun x => (x.1 : (L ⊗[ℚ_[p]] A)ˣ).1) h)),
    fun x => ?_⟩
  obtain ⟨a, ha⟩ := exists_one_tmul_eq σ hσ _ ((mem_twistedCentralizer_gm σ δ A x.1).1 x.2)
  obtain ⟨b, hb⟩ := exists_one_tmul_eq σ hσ _ ((mem_twistedCentralizer_gm σ δ A
    (Units.instInv.inv (x.1 : (L ⊗[ℚ_[p]] A)ˣ))).1 (Subgroup.inv_mem _ x.2))
  have hab : a * b = 1 := hi (by
    rw [map_mul, map_one]
    exact (congrArg₂ (· * ·) ha hb).trans (Units.mul_inv (x.1 : (L ⊗[ℚ_[p]] A)ˣ)))
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, Subtype.ext (Units.ext ha)⟩

/-- The isomorphism `𝔾_m ≅ I_p` over `ℚ_p`, `a ↦ 1 ⊗ a`. -/
def gmJp (hσ : ∀ l, σ l = l → ∃ c, algebraMap ℚ_[p] L c = l) (δ : Lˣ) :
    restrictScalars ℚ ℚ_[p] ⋙ Gm ≅ twistedCentralizer L (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ :=
  NatIso.ofComponents (fun A => MulEquiv.toGrpIso
    (MulEquiv.ofBijective _ (bijective_includeRight_gm σ hσ δ A)))
    fun _ => GrpCat.ext fun _ => Subtype.ext (Units.ext rfl)

/-- The system `(𝔾_m, id, (id))` for a triple `(γ₀; γ, δ)` of `𝔾_m` with `γ(ℓ) = γ₀` for `ℓ ≠ p` and
`N δ = γ₀`. -/
def gmSystem [Algebra.IsAlgebraic ℚ_[p] L] (hσ : ∀ l, σ l = l → ∃ c, algebraMap ℚ_[p] L c = l)
    (γ₀ : ℚˣ) (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℚ_[ℓ]ˣ) (δ : Lˣ)
    (hγ : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p), (γ ℓ hℓ : ℚ_[ℓ]) = ((γ₀ : ℚ) : ℚ_[ℓ]))
    (hδ : Units.val (α := L) (ComplementaryLemmas.twistedNorm (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ) =
      algebraMap ℚ_[p] L (γ₀ : ℚ)) : InnerTwistingSystem Gm p L σ γ₀ γ δ where
  I := Gm
  isCorepresentable := (gmCorepresentableBy ℚ).isCorepresentable
  a := innerTwistOfIso ℚ (AlgebraicClosure ℚ)
    (centralizerIsoSelf Gm (fun A => commute_comp_Gm (K := ℚ) A) γ₀)
  j ℓ _ hℓ := (centralizerIsoSelf _ (commute_comp_Gm (K := ℚ_[ℓ])) (γ ℓ hℓ)).symm
  jp := gmJp σ hσ δ
  anisotropic _ A _ _ := commute_comp_Gm (K := ℝ) A _ _
  compatible ℓ _ hℓ := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom
    refine ⟨ι, 1, ?_, fun x => ?_⟩
    · rw [one_mul, inv_one, mul_one]
      refine Units.ext ((eq_ratCast (ι.comp (algebraMap ℚ _)) (γ₀ : ℚ)).trans ?_)
      exact (map_ratCast (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (γ₀ : ℚ)).symm.trans
        (congrArg _ (hγ ℓ hℓ).symm)
    · rw [one_mul, inv_one, mul_one]
      rfl
  compatible_p := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]).toRingHom
    let τ : L →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p] := IsAlgClosed.lift
    refine ⟨τ, ι, 1, ?_, fun x => ?_⟩
    · rw [one_mul, inv_one, mul_one]
      refine Units.ext ((eq_ratCast (ι.comp (algebraMap ℚ _)) (γ₀ : ℚ)).trans ?_)
      refine Eq.trans ?_ (congrArg τ hδ).symm
      rw [AlgHom.commutes, map_ratCast]
    · rw [one_mul, inv_one, mul_one]
      exact Units.ext ((Algebra.TensorProduct.productMap_apply_tmul τ (AlgHom.id _ _) 1 _).trans
        ((congrArg (· * _) (map_one τ)).trans (one_mul _)))
  unramified _ := Iff.rfl

variable [FiniteDimensional ℚ_[p] L] [IsGalois ℚ_[p] L]

/-- For `L/ℚ_p` cyclic with generator `σ`, the norm `N δ = δ σ(δ) ⋯ σⁿ⁻¹(δ)` of `δ ∈ 𝔾_m(L)` is the
norm of `δ` from `L` to `ℚ_p`. -/
theorem twistedNorm_gm (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (δ : Lˣ) :
    Units.val (α := L) (ComplementaryLemmas.twistedNorm (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ) =
      algebraMap ℚ_[p] L (Algebra.norm ℚ_[p] (δ : L)) := by
  have h : ComplementaryLemmas.twistedNorm (restrictScalars ℚ ℚ_[p] ⋙ Gm) σ δ = (List.ofFn
    fun i : Fin (orderOf σ) => Units.map ((σ ^ (i : ℕ)).toAlgHom : L →* L) δ).prod := rfl
  rw [h, List.prod_ofFn, Units.coe_prod, Algebra.norm_eq_prod_automorphisms]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ⟨fun i j hij =>
    Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 hij), fun g => ?_⟩ _ _ fun i => rfl
  classical
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.1 (hσ g))
  exact ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩

/-- For `𝔾_m` and a cyclic extension `L/ℚ_p` with generator `σ`, a triple `(γ₀; γ, δ)` has a system
`(I, a, (j_ℓ))` exactly if `γ(ℓ) = γ₀` for all `ℓ ≠ p` and `N_{L/ℚ_p} δ = γ₀`.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem nonempty_innerTwistingSystem_gm_iff (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (γ₀ : ℚˣ)
    (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℚ_[ℓ]ˣ) (δ : Lˣ) :
    Nonempty (InnerTwistingSystem Gm p L σ γ₀ γ δ) ↔
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p), (γ ℓ hℓ : ℚ_[ℓ]) = (γ₀ : ℚ)) ∧
        Algebra.norm ℚ_[p] (δ : L) = (γ₀ : ℚ) := by
  constructor
  · rintro ⟨S⟩
    constructor
    · intro ℓ _ hℓ
      obtain ⟨ι, g, h, -⟩ := S.compatible ℓ hℓ
      have h' := congrArg Units.val
        ((mul_inv_cancel_comm (G := (AlgebraicClosure ℚ_[ℓ])ˣ) g _).symm.trans h)
      refine (algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])).injective (Eq.trans h'.symm ?_)
      exact (eq_ratCast (ι.comp (algebraMap ℚ _)) (γ₀ : ℚ)).trans (map_ratCast _ _).symm
    · obtain ⟨τ, ι, g, h, -⟩ := S.compatible_p
      have h' := congrArg Units.val
        ((mul_inv_cancel_comm (G := (AlgebraicClosure ℚ_[p])ˣ) g _).symm.trans h)
      have h'' := congrArg τ (twistedNorm_gm σ hσ δ)
      rw [AlgHom.commutes] at h''
      refine (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
        (h''.symm.trans (h'.symm.trans ?_))
      exact (eq_ratCast (ι.comp (algebraMap ℚ _)) (γ₀ : ℚ)).trans (map_ratCast _ _).symm
  · rintro ⟨hγ, hδ⟩
    refine ⟨gmSystem σ (fun l hl => ?_) γ₀ γ δ hγ (by rw [twistedNorm_gm σ hσ, hδ])⟩
    exact (IsGalois.mem_range_algebraMap_iff_fixed l).2 fun g =>
      (Subgroup.zpowers_le.2 hl : Subgroup.zpowers σ ≤ MulAction.stabilizer _ l) (hσ g)

end MultiplicativeGroup

section Transport

variable {k : Type} [CommRing k] {Ω : Type} [CommRing Ω] [Algebra k Ω]

/-- The inner twisting `φ ∘ a : H₀ → H'` for an inner twisting `a : H₀ → H` and `φ : H ≅ H'`
over `k`; the cocycle is unchanged. -/
def innerTwistTrans {H₀ H H' : CommAlgCat.{0} k ⥤ GrpCat.{0}} (a : InnerTwist k Ω H₀ H)
    (φ : H ≅ H') : InnerTwist k Ω H₀ H' where
  iso := a.iso ≪≫ Functor.isoWhiskerLeft _ φ
  isInner τ := by
    obtain ⟨g, hg⟩ := a.isInner τ
    refine ⟨g, fun x => ?_⟩
    change (a.iso.inv.app _).hom ((φ.inv.app _).hom ((H'.map _).hom ((φ.hom.app _).hom
      ((a.iso.hom.app _).hom ((H₀.map (galoisHom k Ω τ.symm)).hom x))))) = _
    rw [inv_map_hom_apply]
    exact hg x

/-- An isomorphism of `ℚ`-groups preserves the points over the finite adeles. -/
theorem isAdelicFamily_iff_of_iso {H H' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : H ≅ H') (p : ℕ)
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ])) :
    ComplementaryLemmas.IsAdelicFamily H p x ↔
      ComplementaryLemmas.IsAdelicFamily H' p fun ℓ _ hℓ => (φ.hom.app _).hom (x ℓ hℓ) := by
  refine ⟨fun ⟨y, hy⟩ => ⟨(φ.hom.app _).hom y, fun ℓ _ hℓ => ?_⟩,
    fun ⟨y, hy⟩ => ⟨(φ.inv.app _).hom y, fun ℓ _ hℓ => ?_⟩⟩
  · have h := congrArg (fun f => f.hom y) (φ.hom.naturality (ComplementaryLemmas.adelesToPadic ℓ))
    exact h.symm.trans (congrArg (φ.hom.app _).hom (hy ℓ hℓ))
  · have h := congrArg (fun f => f.hom y) (φ.inv.naturality (ComplementaryLemmas.adelesToPadic ℓ))
    exact h.symm.trans ((congrArg (φ.inv.app _).hom (hy ℓ hℓ)).trans
      (congrArg (fun f => f.hom (x ℓ hℓ)) (φ.hom_inv_id_app _)))

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {p : ℕ} [Fact p.Prime]
  {L : Type} [CommRing L] [Algebra ℚ_[p] L] {σ : L ≃ₐ[ℚ_[p]] L} {γ₀ : G.obj (.of ℚ ℚ)}
  {γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ])}
  {δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)}

/-- The comparison of `j ∘ a` with `ad g` is that of `(j ∘ φ⁻¹) ∘ (φ ∘ a)` for `φ : I ≅ I'`. -/
theorem isInnerComparison_trans {I I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    {a : InnerTwist ℚ (AlgebraicClosure ℚ) (centralizer G γ₀) I} (φ : I ≅ I') {K : Type} [Field K]
    [Algebra ℚ K] {J : CommAlgCat.{0} K ⥤ GrpCat.{0}} {j : restrictScalars ℚ K ⋙ I ≅ J}
    {u : J.obj (.of K (AlgebraicClosure K)) →*
      G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)))}
    {c : G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)))}
    (h : ComplementaryLemmas.IsInnerComparison a j u c) :
    ComplementaryLemmas.IsInnerComparison (innerTwistTrans a φ)
      (Functor.isoWhiskerLeft _ φ.symm ≪≫ j) u c := by
  obtain ⟨ι, g, h1, h2⟩ := h
  refine ⟨ι, g, h1, fun x => ?_⟩
  refine Eq.trans ?_ (h2 x)
  refine congrArg (fun y => u ((j.hom.app _).hom y)) ?_
  exact inv_map_hom_apply φ _ _

/-- The system `(I', φ ∘ a, (j_ℓ ∘ φ⁻¹))` obtained from `(I, a, (j_ℓ))` and `φ : I ≅ I'`. -/
def transport (S : InnerTwistingSystem G p L σ γ₀ γ δ) {I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    (φ : S.I ≅ I') : InnerTwistingSystem G p L σ γ₀ γ δ where
  I := I'
  isCorepresentable :=
    have := S.isCorepresentable
    corepresentable_of_natIso _ (Functor.isoWhiskerRight φ (forget GrpCat))
  a := innerTwistTrans S.a φ
  j ℓ _ hℓ := Functor.isoWhiskerLeft _ φ.symm ≪≫ S.j ℓ hℓ
  jp := Functor.isoWhiskerLeft _ φ.symm ≪≫ S.jp
  anisotropic μ A t y := by
    let ψ := Functor.isoWhiskerLeft (restrictScalars ℚ ℝ) φ
    have h := (S.anisotropic (μ ≫ ψ.inv) A t ((ψ.inv.app A).hom y)).map (ψ.hom.app A).hom
    rw [hom_inv_app_apply] at h
    change Commute ((ψ.hom.app A).hom ((ψ.inv.app A).hom ((μ.app A).hom t))) y at h
    rwa [hom_inv_app_apply] at h
  compatible ℓ _ hℓ := isInnerComparison_trans φ (S.compatible ℓ hℓ)
  compatible_p := S.compatible_p.imp fun _ => isInnerComparison_trans φ
  unramified x := (isAdelicFamily_iff_of_iso φ.symm p x).trans (S.unramified _)

/-- `φ : I ≅ I'` is an isomorphism `(I, a, (j_ℓ)) ≅ (I', φ ∘ a, (j_ℓ ∘ φ⁻¹))` (with `g = 1`). -/
def isoTransport (S : InnerTwistingSystem G p L σ γ₀ γ δ) {I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
    (φ : S.I ≅ I') : InnerTwistingSystem.Iso S (transport S φ) where
  iso := φ
  a_inner := ⟨1, fun x => by
    simp only [one_mul, inv_one, mul_one]
    rfl⟩
  j_comp ℓ _ hℓ := by
    change Functor.whiskerLeft _ φ.hom ≫ Functor.whiskerLeft _ φ.inv ≫ (S.j ℓ hℓ).hom = _
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, φ.hom_inv_id, Functor.whiskerLeft_id',
      Category.id_comp]
  jp_comp := by
    change Functor.whiskerLeft _ φ.hom ≫ Functor.whiskerLeft _ φ.inv ≫ S.jp.hom = _
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, φ.hom_inv_id, Functor.whiskerLeft_id',
      Category.id_comp]

/-- Transport of structure: every isomorphism `φ : I ≅ I'` of `ℚ`-groups is an isomorphism of
`(I, a, (j_ℓ))` with another system for the same triple.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem exists_iso_iso_eq (S : InnerTwistingSystem G p L σ γ₀ γ δ)
    {I' : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} (φ : S.I ≅ I') :
    ∃ (S' : InnerTwistingSystem G p L σ γ₀ γ δ) (h : S'.I = I') (ψ : S.Iso S'),
      ψ.iso ≪≫ eqToIso h = φ :=
  ⟨transport S φ, rfl, isoTransport S φ, Iso.ext (Category.comp_id _)⟩

/-- The group `I` of a system is never `GL₂`, which is not anisotropic modulo its centre over `ℝ`.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem isEmpty_iso_GL2 (S : InnerTwistingSystem G p L σ γ₀ γ δ) : IsEmpty (S.I ≅ GL2 ℚ) :=
  ⟨fun φ => not_isAnisotropicModCentre_GL2 (transport S φ).anisotropic⟩

end Transport

section AdelicFamily

open ComplementaryLemmas ComplementaryLemmas.FiniteAdeles Filter

variable {H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {R : CommAlgCat.{0} ℚ}

/-- The value `r(x) ∈ ℚ_ℓ` of a function `r` of the coordinate ring at a point `x ∈ H(ℚ_ℓ)`. -/
def value (h : (H ⋙ forget GrpCat).CorepresentableBy R) {ℓ : ℕ} [Fact ℓ.Prime]
    (x : (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ])) : R →+* ℚ_[ℓ] :=
  (h.homEquiv.symm x).hom.toRingHom

/-- A family of points `x_ℓ ∈ H(ℚ_ℓ)` of an affine group scheme comes from a point over the finite
adeles exactly if each function of the coordinate ring is integral at almost all `x_ℓ`.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem isAdelicFamily_iff_eventually (h : (H ⋙ forget GrpCat).CorepresentableBy R) (p : ℕ)
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ])) :
    IsAdelicFamily H p x ↔
      ∀ r : R, ∀ᶠ ℓ : ℕ in cofinite, ∀ [Fact ℓ.Prime] (hℓ : ℓ ≠ p), ‖value h (x ℓ hℓ) r‖ ≤ 1 := by
  constructor
  · rintro ⟨y, hy⟩ r
    refine (eventually_norm_component_le_one ((h.homEquiv.symm y).hom r)).mono fun ℓ hr _ hℓ => ?_
    have h2 : component ℓ ((h.homEquiv.symm y).hom r) = value h (x ℓ hℓ) r :=
      (congrArg (fun f => f.hom r) (h.homEquiv_symm_comp y (adelesToPadic ℓ))).trans
        (congrArg (fun z => value h z r) (hy ℓ hℓ))
    rw [← h2]
    exact hr
  · intro hx
    classical
    let f (ℓ : ℕ) [Fact ℓ.Prime] : R →+* ℚ_[ℓ] :=
      if hℓ : ℓ ≠ p then value h (x ℓ hℓ) else (algebraMap ℚ ℚ_[ℓ]).comp
        (h.homEquiv.symm (1 : H.obj (.of ℚ ℚ))).hom.toRingHom
    have hf' (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) : f ℓ = value h (x ℓ hℓ) := dif_pos hℓ
    have hf (r : R) : ∀ᶠ ℓ : ℕ in cofinite, ∀ [Fact ℓ.Prime], ‖f ℓ r‖ ≤ 1 := by
      filter_upwards [hx r, (Set.finite_singleton p).compl_mem_cofinite] with ℓ h1 hℓ _
      rw [hf' ℓ hℓ]
      exact h1 hℓ
    choose y hy using fun r => exists_component_eq (fun ℓ _ => f ℓ r) (hf r)
    let g : R →+* IsDedekindDomain.FiniteAdeleRing ℤ ℚ :=
      { toFun := y
        map_one' := ext_component fun ℓ _ => by rw [hy, map_one, map_one]
        map_mul' := fun a b => ext_component fun ℓ _ => by rw [hy, map_mul, map_mul, hy, hy]
        map_zero' := ext_component fun ℓ _ => by rw [hy, map_zero, map_zero]
        map_add' := fun a b => ext_component fun ℓ _ => by rw [hy, map_add, map_add, hy, hy] }
    refine ⟨h.homEquiv (ratAlgebraMap g), fun ℓ _ hℓ => ?_⟩
    refine (h.homEquiv_comp (adelesToPadic ℓ) (ratAlgebraMap g)).symm.trans ?_
    have h2 : ratAlgebraMap g ≫ adelesToPadic ℓ = h.homEquiv.symm (x ℓ hℓ) :=
      CommAlgCat.hom_ext (AlgHom.ext fun r => (hy r ℓ).trans (congrArg (fun k => k r) (hf' ℓ hℓ)))
    rw [h2, Equiv.apply_symm_apply]

/-- A family of points of an affine group scheme comes from a point over the finite adeles if almost
all of them are `1`. -/
theorem isAdelicFamily_of_eventually_eq_one (hH : (H ⋙ forget GrpCat).IsCorepresentable) (p : ℕ)
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (hx : ∀ᶠ ℓ : ℕ in cofinite, ∀ [Fact ℓ.Prime] (hℓ : ℓ ≠ p), x ℓ hℓ = 1) :
    IsAdelicFamily H p x := by
  obtain ⟨R, ⟨h⟩⟩ := hH
  refine (isAdelicFamily_iff_eventually h p x).2 fun r => ?_
  have h1 := (isAdelicFamily_iff_eventually h p fun _ _ _ => 1).1 ⟨1, fun ℓ _ _ => map_one _⟩ r
  filter_upwards [h1, hx] with ℓ h1 h2 _ hℓ
  rw [h2 hℓ]
  exact h1 hℓ

end AdelicFamily

section Adjoint

variable {K : Type} [CommRing K] (H : CommAlgCat.{0} K ⥤ GrpCat.{0})

/-- The centralizer of `1` is the whole functor. -/
def centralizerOneIso : centralizer H 1 ≅ H :=
  subgroupFunctorIsoOfMem H _ (fun _ _ _ => centralizerSubgroup_one H _ _)
    (centralizerSubgroup_one H)

theorem mem_twistedCentralizerSubgroup_one (A : CommAlgCat.{0} K) (x : H.obj (.of K (K ⊗[K] A))) :
    x ∈ twistedCentralizerSubgroup K H AlgEquiv.refl 1 A :=
  (mem_twistedCentralizerSubgroup_refl H 1 A x).2 (by simp)

/-- For `L = K`, `σ = id` and `δ = 1` the group `G_{δσ}` is the whole functor, `x ↦ 1 ⊗ x`. -/
def twistedCentralizerOneIso : H ≅ twistedCentralizer K H AlgEquiv.refl 1 :=
  (Functor.leftUnitor H).symm ≪≫ Functor.isoWhiskerRight
    (MonoidalCategory.leftUnitorNatIso (CommAlgCat.{0} K)).symm H ≪≫
    (subgroupFunctorIsoOfMem (tensorLeft K K ⋙ H) _
      (fun _ _ _ => mem_twistedCentralizerSubgroup_one H _ _)
      (mem_twistedCentralizerSubgroup_one H)).symm

theorem twistedNorm_one {L : Type} [CommRing L] [Algebra K L] (σ : L ≃ₐ[K] L) :
    ComplementaryLemmas.twistedNorm H σ 1 = 1 := by
  rw [ComplementaryLemmas.twistedNorm]
  exact List.prod_eq_one (by simp)

/-- The map `l ⊗ x ↦ l x` undoes `twistedCentralizerOneIso`. -/
theorem productMap_twistedCentralizerOneIso (A : CommAlgCat.{0} K) (x : H.obj A) :
    (H.map (CommAlgCat.ofHom (Algebra.TensorProduct.productMap (Algebra.ofId K A)
      (AlgHom.id K A)))).hom (((twistedCentralizerOneIso H).hom.app A).hom x).1 = x := by
  have e : (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[K] K ⊗[K] A) :
      A ⟶ .of K (K ⊗[K] A)) ≫ CommAlgCat.ofHom (Algebra.TensorProduct.productMap (Algebra.ofId K A)
      (AlgHom.id K A)) = 𝟙 A :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => by simp)
  have h := congrArg (fun f => (H.map f).hom x) e
  rw [H.map_comp, H.map_id] at h
  exact h

theorem pointOver_self {k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω]
    (H : CommAlgCat.{0} k ⥤ GrpCat.{0}) (g : H.obj ((restrictScalars k Ω).obj (.of Ω Ω))) :
    pointOver H g (.of Ω Ω) = g := by
  have e : CommAlgCat.ofHom (Algebra.ofId Ω (CommAlgCat.of Ω Ω)) = 𝟙 _ :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [pointOver, e, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- An affine group scheme takes injective maps of algebras to injective maps of points. -/
theorem map_injective_of_isCorepresentable {H : CommAlgCat.{0} K ⥤ GrpCat.{0}}
    (hH : (H ⋙ forget GrpCat).IsCorepresentable) {A B : CommAlgCat.{0} K} (f : A ⟶ B)
    (hf : Function.Injective f.hom) : Function.Injective (H.map f).hom := by
  intro x y hxy
  obtain ⟨R, ⟨h⟩⟩ := hH
  refine h.homEquiv.symm.injective (CommAlgCat.hom_ext (AlgHom.ext fun r => hf ?_))
  have h1 := (h.homEquiv_symm_comp x f).trans ((congrArg h.homEquiv.symm hxy).trans
    (h.homEquiv_symm_comp y f).symm)
  exact congrArg (fun k => k.hom r) h1

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}

/-- The component in `G(ℚ_ℓ)` of a point over the finite adeles. -/
def localPoint (y : G.obj (.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ))) (ℓ : ℕ) [Fact ℓ.Prime] :
    (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ]) :=
  (G.map (ComplementaryLemmas.adelesToPadic ℓ)).hom y

theorem isAdelicFamily_conj_iff (p : ℕ)
    (y : G.obj (.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)))
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ])) :
    ComplementaryLemmas.IsAdelicFamily G p x ↔ ComplementaryLemmas.IsAdelicFamily G p fun ℓ _ hℓ =>
      localPoint y ℓ * x ℓ hℓ * (localPoint y ℓ)⁻¹ := by
  refine ⟨fun ⟨z, hz⟩ => ⟨y * z * y⁻¹, fun ℓ _ hℓ => ?_⟩,
    fun ⟨z, hz⟩ => ⟨y⁻¹ * z * y, fun ℓ _ hℓ => ?_⟩⟩
  · rw [map_mul, map_mul, map_inv, hz ℓ hℓ]
    rfl
  · rw [map_mul, map_mul, map_inv, hz ℓ hℓ]
    change (localPoint y ℓ)⁻¹ * (localPoint y ℓ * x ℓ hℓ * (localPoint y ℓ)⁻¹) * localPoint y ℓ = _
    group

/-- For an affine group `G` over `ℚ`, anisotropic modulo its centre over `ℝ`, and a point `(h_ℓ)` of
it over the finite adeles, the system `(G, id, (ad h_ℓ))` for the triple `(1; 1, 1)`. -/
def adSystem (p : ℕ) [Fact p.Prime] (hG : (G ⋙ forget GrpCat).IsCorepresentable)
    (hG' : IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ G))
    (y : G.obj (.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ))) :
    InnerTwistingSystem G p ℚ_[p] AlgEquiv.refl 1 (fun _ _ _ => 1) 1 where
  I := G
  isCorepresentable := hG
  a := innerTwistOfIso ℚ (AlgebraicClosure ℚ) (centralizerOneIso G)
  j ℓ _ _ := conjIso G (localPoint y ℓ) ≪≫ (centralizerOneIso _).symm
  jp := twistedCentralizerOneIso _
  anisotropic := hG'
  compatible ℓ _ hℓ := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[ℓ]).toRingHom
    refine ⟨ι, pointOver G (localPoint y ℓ) _, ?_, fun x => rfl⟩
    rw [point, map_one, map_one, mul_one, mul_inv_cancel]
    exact (map_one _).symm
  compatible_p := by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
    let ι := (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ_[p]).toRingHom
    refine ⟨Algebra.ofId _ _, ι, 1, ?_, fun x => ?_⟩
    · rw [point, map_one, map_one, mul_one, mul_inv_cancel]
      exact ((congrArg _ (twistedNorm_one _ _)).trans (map_one _)).symm
    · rw [one_mul, inv_one, mul_one]
      exact productMap_twistedCentralizerOneIso (restrictScalars ℚ ℚ_[p] ⋙ G)
        (.of ℚ_[p] (AlgebraicClosure ℚ_[p])) ((G.map (ComplementaryLemmas.closureIdentity ι)).hom x.1)
  unramified x := by
    rw [isAdelicFamily_conj_iff p y x]
    refine iff_of_eq (congrArg (ComplementaryLemmas.IsAdelicFamily G p) ?_)
    funext ℓ _ hℓ
    exact (congrArg (fun g => g * x ℓ hℓ * g⁻¹) (pointOver_self G (localPoint y ℓ))).symm

/-- If the systems of two points `(h_ℓ)` and `(h'_ℓ)` are isomorphic, then `ad h_ℓ` and `ad h'_ℓ`
agree on the rational points. -/
theorem conj_eq_of_iso {p : ℕ} [Fact p.Prime] {hG : (G ⋙ forget GrpCat).IsCorepresentable}
    {hG' : IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ G)}
    {y y' : G.obj (.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ))}
    (ψ : (adSystem p hG hG' y).Iso (adSystem p hG hG' y')) (x : G.obj (.of ℚ ℚ)) (ℓ : ℕ)
    [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    MulAut.conj (localPoint y' ℓ) (point G _ x) = MulAut.conj (localPoint y ℓ) (point G _ x) := by
  have h1 : (ψ.iso.hom.app (.of ℚ ℚ)).hom x = x := by
    have h2 : Functor.whiskerLeft (restrictScalars ℚ ℚ_[p]) ψ.iso.hom = 𝟙 _ := by
      have h3 := ψ.jp_comp
      change _ ≫ (twistedCentralizerOneIso _).hom = (twistedCentralizerOneIso _).hom at h3
      exact (Iso.cancel_iso_hom_right _ _ (twistedCentralizerOneIso _)).1
        (h3.trans (Category.id_comp _).symm)
    let f : CommAlgCat.of ℚ ℚ ⟶ (restrictScalars ℚ ℚ_[p]).obj (.of ℚ_[p] ℚ_[p]) :=
      CommAlgCat.ofHom (Algebra.ofId ℚ _)
    refine map_injective_of_isCorepresentable hG f (algebraMap ℚ ℚ_[p]).injective ?_
    have h3 := congrArg (fun k => (k.app (.of ℚ_[p] ℚ_[p])).hom ((G.map f).hom x)) h2
    have h4 := congrArg (fun k => k.hom x) (ψ.iso.hom.naturality f)
    exact h4.symm.trans h3
  let f : CommAlgCat.of ℚ ℚ ⟶ (restrictScalars ℚ ℚ_[ℓ]).obj (.of ℚ_[ℓ] ℚ_[ℓ]) :=
    CommAlgCat.ofHom (Algebra.ofId ℚ _)
  have h2 : (ψ.iso.hom.app _).hom ((G.map f).hom x) = (G.map f).hom x :=
    (congrArg (fun k => k.hom x) (ψ.iso.hom.naturality f)).trans (congrArg (G.map f).hom h1)
  have h3 := congrArg (fun k => ((k.app (.of ℚ_[ℓ] ℚ_[ℓ])).hom ((G.map f).hom x)).1) (ψ.j_comp ℓ hℓ)
  change MulAut.conj (pointOver G (localPoint y' ℓ) _) ((ψ.iso.hom.app _).hom ((G.map f).hom x)) =
    MulAut.conj (pointOver G (localPoint y ℓ) _) ((G.map f).hom x) at h3
  rwa [h2, pointOver_self, pointOver_self] at h3

end Adjoint

section Quaternions

open ComplementaryLemmas Filter
open scoped Quaternion

/-- The quaternion `i` as a unit. -/
def unitI (A : Type) [CommRing A] : ℍ[A]ˣ :=
  QuaternionGroup.unitOfNormSq ⟨0, 1, 0, 0⟩ 1 ((Quaternion.normSq_def' _).trans (by simp))

/-- The quaternion `j` as a unit. -/
def unitJ (A : Type) [CommRing A] : ℍ[A]ˣ :=
  QuaternionGroup.unitOfNormSq ⟨0, 0, 1, 0⟩ 1 ((Quaternion.normSq_def' _).trans (by simp))

/-- The quaternion `k` as a unit. -/
def unitK (A : Type) [CommRing A] : ℍ[A]ˣ :=
  QuaternionGroup.unitOfNormSq ⟨0, 0, 0, 1⟩ 1 ((Quaternion.normSq_def' _).trans (by simp))

theorem isAnisotropicModCentre_units :
    IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ QuaternionGroup.units ℚ) :=
  QuaternionGroup.commute_cocharacter (K := ℝ)

/-- For the units of the Hamilton quaternions the triple `(1; 1, 1)` has two systems that are not
isomorphic: for the second one `j_3` is changed by conjugation with the quaternion `i`.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem exists_not_nonempty_iso :
    ∃ S S' : InnerTwistingSystem (QuaternionGroup.units ℚ) 2 ℚ_[2] AlgEquiv.refl 1
      (fun _ _ _ => 1) 1, ¬ Nonempty (S.Iso S') := by
  classical
  let x (ℓ : ℕ) [Fact ℓ.Prime] (_ : ℓ ≠ 2) : ℍ[ℚ_[ℓ]]ˣ := if ℓ = 3 then unitI _ else 1
  obtain ⟨y, hy⟩ := isAdelicFamily_of_eventually_eq_one (H := QuaternionGroup.units ℚ)
    inferInstance 2 x (by
      filter_upwards [(Set.finite_singleton 3).compl_mem_cofinite] with ℓ hℓ _ _
      exact if_neg hℓ)
  refine ⟨adSystem 2 inferInstance isAnisotropicModCentre_units 1,
    adSystem 2 inferInstance isAnisotropicModCentre_units y, fun ⟨ψ⟩ => ?_⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := conj_eq_of_iso ψ (unitJ ℚ) 3 (by decide)
  have h1 : localPoint y 3 = unitI ℚ_[3] := (hy 3 (by decide)).trans (if_pos rfl)
  have h2 : localPoint (G := QuaternionGroup.units ℚ) 1 3 = 1 := map_one _
  have h3 : point (QuaternionGroup.units ℚ) ((restrictScalars ℚ ℚ_[3]).obj (.of ℚ_[3] ℚ_[3]))
      (unitJ ℚ) = unitJ ℚ_[3] :=
    Units.ext (Quaternion.ext _ _ (map_zero (algebraMap ℚ ℚ_[3])) (map_zero (algebraMap ℚ ℚ_[3]))
      (map_one (algebraMap ℚ ℚ_[3])) (map_zero (algebraMap ℚ ℚ_[3])))
  rw [h1, h2, h3, map_one] at h
  have h4 : unitI ℚ_[3] * unitJ ℚ_[3] = unitJ ℚ_[3] * unitI ℚ_[3] := mul_inv_eq_iff_eq_mul.1 h
  have h5 := (Quaternion.imK_mul (unitI ℚ_[3]).1 (unitJ ℚ_[3]).1).symm.trans
    ((congrArg (fun q => q.1.imK) h4).trans (Quaternion.imK_mul _ _))
  change (0 : ℚ_[3]) * 0 + 1 * 1 - 0 * 0 + 0 * 0 = 0 * 0 + 0 * 0 - 1 * 1 + 0 * 0 at h5
  norm_num at h5

theorem map_unitK {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    Units.map (QuaternionGroup.map f : ℍ[A] →* ℍ[B]) (unitK A) = unitK B :=
  Units.ext (Quaternion.ext _ _ (map_zero f) (map_zero f) (map_zero f) (map_one f))

theorem one_add_sq_add_sq_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (a b : ℤ) :
    (1 + a ^ 2 + b ^ 2 : ℚ_[ℓ]) ≠ 0 := by
  have h : (1 + a ^ 2 + b ^ 2 : ℤ) ≠ 0 := by positivity
  exact_mod_cast h

/-- The quaternion `1 + a i + b j` as a unit over `ℚ_ℓ`, for integers `a` and `b`. -/
def unitAB (ℓ : ℕ) [Fact ℓ.Prime] (a b : ℤ) : ℍ[ℚ_[ℓ]]ˣ :=
  QuaternionGroup.unitOfNormSq ⟨1, a, b, 0⟩ (Units.mk0 _ (one_add_sq_add_sq_ne_zero ℓ a b))
    ((Quaternion.normSq_def' _).trans (by simp))

theorem imK_conj_unitK (ℓ : ℕ) [Fact ℓ.Prime] (a b : ℤ) :
    (unitAB ℓ a b * unitK ℚ_[ℓ] * (unitAB ℓ a b)⁻¹).1.imK = 2 / (1 + a ^ 2 + b ^ 2) - 1 := by
  let u : ℍ[ℚ_[ℓ]] := (unitAB ℓ a b).1
  let v : ℍ[ℚ_[ℓ]] := (unitK ℚ_[ℓ]).1
  have hu : u.re = 1 ∧ u.imI = a ∧ u.imJ = b ∧ u.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hv : v.re = 0 ∧ v.imI = 0 ∧ v.imJ = 0 ∧ v.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  have h : (unitAB ℓ a b * unitK ℚ_[ℓ] * (unitAB ℓ a b)⁻¹).1 =
    u * v * ((1 + a ^ 2 + b ^ 2 : ℚ_[ℓ])⁻¹ • star u) := rfl
  have h0 := one_add_sq_add_sq_ne_zero ℓ a b
  rw [h]
  simp only [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, hu.1, hu.2.1,
    hu.2.2.1, hu.2.2.2, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, smul_eq_mul]
  field_simp
  ring

theorem eq_two_of_norm_two_div_sub_one_le (ℓ : ℕ) [hp : Fact ℓ.Prime] {n : ℤ}
    (hn : (n : ℚ_[ℓ]) ≠ 0) (hd : (ℓ : ℤ) ∣ n) (h : ‖(2 / n - 1 : ℚ_[ℓ])‖ ≤ 1) : ℓ = 2 := by
  have h1 : ‖(2 / n : ℚ_[ℓ])‖ ≤ 1 := by
    have h2 := (Padic.nonarchimedean (2 / n - 1 : ℚ_[ℓ]) 1).trans (max_le h norm_one.le)
    rwa [sub_add_cancel] at h2
  rw [norm_div, div_le_one (norm_pos_iff.2 hn)] at h1
  have h2 : ‖((2 : ℕ) : ℚ_[ℓ])‖ < 1 := h1.trans_lt (Padic.norm_intCast_lt_one_iff.2 hd)
  exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 (Padic.norm_natCast_lt_one_iff.1 h2)

/-- The comparisons `j_ℓ` of a system are unramified at almost all `ℓ`: if `I` is the group of units
of the Hamilton quaternions and `j_ℓ` is conjugation by `1 + a_ℓ i + b_ℓ j` for integers `a_ℓ` and
`b_ℓ`, then almost no `ℓ` divides `1 + a_ℓ² + b_ℓ²`, although each single `j_ℓ` is compatible with
the inner twisting.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
theorem eventually_not_dvd_of_conj (S : InnerTwistingSystem (QuaternionGroup.units ℚ) 2 ℚ_[2]
      AlgEquiv.refl 1 (fun _ _ _ => 1) 1) (φ : QuaternionGroup.units ℚ ≅ S.I) (a b : ℕ → ℤ)
    (hj : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2), ∃ h : ℍ[ℚ_[ℓ]]ˣ, h.1 = ⟨1, a ℓ, b ℓ, 0⟩ ∧
      ∀ x : ℍ[ℚ_[ℓ]]ˣ, Subtype.val (((S.j ℓ hℓ).hom.app (.of ℚ_[ℓ] ℚ_[ℓ])).hom
        ((φ.hom.app _).hom x)) = h * x * h⁻¹) :
    ∀ᶠ ℓ : ℕ in cofinite, ℓ.Prime → ¬ (ℓ : ℤ) ∣ 1 + a ℓ ^ 2 + b ℓ ^ 2 := by
  have h1 : IsAdelicFamily (QuaternionGroup.units ℚ) 2 fun ℓ _ _ => unitK ℚ_[ℓ] :=
    ⟨unitK (IsDedekindDomain.FiniteAdeleRing ℤ ℚ), fun ℓ _ _ =>
      map_unitK (FiniteAdeles.component ℓ)⟩
  obtain ⟨z, hz⟩ := (S.unramified _).1 ((isAdelicFamily_iff_of_iso φ 2 _).1 h1)
  let w : ℍ[IsDedekindDomain.FiniteAdeleRing ℤ ℚ]ˣ := z
  filter_upwards [FiniteAdeles.eventually_norm_component_le_one w.1.imK,
    (Set.finite_singleton 2).compl_mem_cofinite] with ℓ h2 hℓ hp hd
  have : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨h, hh, hx⟩ := hj ℓ hℓ
  obtain rfl : h = unitAB ℓ (a ℓ) (b ℓ) := Units.ext hh
  have h3 : FiniteAdeles.component ℓ w.1.imK =
      2 / ((1 + a ℓ ^ 2 + b ℓ ^ 2 : ℤ) : ℚ_[ℓ]) - 1 := by
    push_cast
    rw [← imK_conj_unitK]
    exact congrArg (fun q : ℍ[ℚ_[ℓ]]ˣ => q.1.imK) ((hz ℓ hℓ).trans (hx _))
  exact hℓ (eq_two_of_norm_two_div_sub_one_le ℓ
    (by exact_mod_cast one_add_sq_add_sq_ne_zero ℓ (a ℓ) (b ℓ)) hd (h3 ▸ h2))

end Quaternions

end KottwitzTriple.Prep
