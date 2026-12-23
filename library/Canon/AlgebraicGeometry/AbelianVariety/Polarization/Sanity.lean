import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism.Sanity
import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure.Sanity
import Canon.Lemmas.ComplementaryLemmas.EllipticUniformization.Uniformization
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Datum
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticTorsion
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Models.Point
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.Positivity
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Lie
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.PolarizationForm

open CategoryTheory Opposite
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.NeronSeveri.Sanity

open IsogenyCategory.Sanity Scheme MonoidalCategory CartesianMonoidalCategory MonObj
open ComplementaryLemmas.WeilPairing (along_toHom pointClass_eq_along tateMap_comp)

/-- The Néron–Severi datum of the zero abelian variety `Spec ℚ`: `A^∨ = 0` and `NS(A) = 0`. -/
noncomputable abbrev zeroDatum : NeronSeveri (zero ℚ ℚ) :=
  ComplementaryLemmas.NeronSeveriPoint.datum ℚ

/-- Degenerate case: the zero abelian variety has a Néron–Severi datum (the trivial class is
ample). -/
theorem nonempty_zero : Nonempty (NeronSeveri (zero ℚ ℚ)) :=
  ⟨zeroDatum⟩

variable {K : Type u} [Field K] {A : IsogenyCategory K ℚ} (N : NeronSeveri A)

/-- Over an algebraically closed field of characteristic zero every abelian variety has a
Néron–Severi datum. -/
theorem nonempty_neronSeveri [IsAlgClosed K] [CharZero K] (A : IsogenyCategory K ℚ) :
    Nonempty (NeronSeveri A) :=
  ComplementaryLemmas.NeronSeveri.nonempty_neronSeveri A

/-- `L` and `L'` have the same class in `NS(A)` if and only if `m^*L ⊗ p^*L⁻¹ ⊗ q^*L⁻¹` and
`m^*L' ⊗ p^*L'⁻¹ ⊗ q^*L'⁻¹` are isomorphic on `A × A`. -/
theorem classOf_eq_iff {L L' : A.toOver.left.Modules} (hL : L.IsInvertible)
    (hL' : L'.IsInvertible) :
    N.classOf (.mk L hL) = N.classOf (.mk L' hL') ↔
      LineClass.along μ[A.toOver] (.mk L hL) / (LineClass.along (fst _ A.toOver) (.mk L hL) *
          LineClass.along (snd A.toOver _) (.mk L hL)) =
        LineClass.along μ[A.toOver] (.mk L' hL') / (LineClass.along (fst _ A.toOver) (.mk L' hL') *
          LineClass.along (snd A.toOver _) (.mk L' hL')) := by
  rw [along_toHom, along_toHom, mul_div_cancel_right, mul_div_cancel_right, ← pointClass_eq_along,
    ← pointClass_eq_along]
  exact ⟨fun h => by rw [h], fun h => N.toHom_injective (HomGroup.ext
    (N.isDual.eq_of_classAt_eq N.isTensorLaw h))⟩

/-- `NS(A)` is determined by `A`: two data of `A` have the same group of classes. -/
theorem exists_addEquiv (N' : NeronSeveri A) :
    ∃ e : N.carrier ≃+ N'.carrier, ∀ L, e (N.classOf L) = N'.classOf L := by
  have h (N N' : NeronSeveri A) (L L' : A.toOver.left.Pic) (h : N.classOf L = N.classOf L') :
      N'.classOf L = N'.classOf L' := by
    induction L using Quotient.inductionOn with | h L
    induction L' using Quotient.inductionOn with | h L'
    exact (classOf_eq_iff N' L.2 L'.2).2 ((classOf_eq_iff N L.2 L'.2).1 h)
  have hs (N N' : NeronSeveri A) (L : A.toOver.left.Pic) :
      N'.classOf (Function.surjInv N.classOf_surjective (N.classOf L)) = N'.classOf L :=
    h N N' _ _ (Function.surjInv_eq _ _)
  refine ⟨{
    toFun x := N'.classOf (Function.surjInv N.classOf_surjective x)
    invFun x := N.classOf (Function.surjInv N'.classOf_surjective x)
    left_inv x := (hs N' N _).trans (Function.surjInv_eq _ x)
    right_inv x := (hs N N' _).trans (Function.surjInv_eq _ x)
    map_add' x y := ?_ }, hs N N'⟩
  obtain ⟨L, rfl⟩ := N.classOf_surjective x
  obtain ⟨M, rfl⟩ := N.classOf_surjective y
  induction L using Quotient.inductionOn with | h L
  induction M using Quotient.inductionOn with | h M
  have h1 := N.classOf_tensorObj L.1 M.1 L.2 M.2 (L.2.tensorObj M.2)
  exact (congrArg (fun x => N'.classOf (Function.surjInv N.classOf_surjective x)) h1.symm).trans
    ((hs N N' _).trans ((N'.classOf_tensorObj L.1 M.1 L.2 M.2 (L.2.tensorObj M.2)).trans
      (congrArg₂ (· + ·) (hs N N' _).symm (hs N N' _).symm)))

/-- Degenerate case: if every morphism `A → A^∨` is trivial (as for `A = 0`), then `NS(A) = 0`. -/
theorem subsingleton_carrier (h : ∀ f g : A.toOver ⟶ N.dual.toOver, f = g) :
    Subsingleton N.carrier :=
  ⟨fun _ _ => N.toHom_injective (HomGroup.ext (h _ _))⟩

/-- Isomorphic sheaves have the same class. -/
theorem classOf_eq_of_iso {L M : A.toOver.left.Modules} (hL : L.IsInvertible) (hM : M.IsInvertible)
    (e : L ≅ M) : N.classOf (.mk L hL) = N.classOf (.mk M hM) :=
  congrArg N.classOf (Quotient.sound ⟨ObjectProperty.isoMk _ e⟩)

/-- The class of `L^k` is `k` times that of `L`. -/
theorem classOf_tensorPower {L : A.toOver.left.Modules} (hL : L.IsInvertible) (k : ℕ)
    (hk : (L.tensorPower k).IsInvertible) :
    N.classOf (.mk (L.tensorPower k) hk) = k • N.classOf (.mk L hL) := by
  induction k with
  | zero =>
    have h := (classOf_eq_of_iso N (hk.tensorObj hk) hk (Modules.tensorUnitIso _)).symm.trans
      (N.classOf_tensorObj _ _ hk hk (hk.tensorObj hk))
    rw [zero_nsmul]
    exact left_eq_add.1 h
  | succ k ih =>
    have hk' : (L.tensorPower k).IsInvertible := StatementNotions.isInvertible_tensorPower hL k
    exact (N.classOf_tensorObj _ _ hk' hL hk).trans (by rw [ih hk', succ_nsmul])

/-- Positive multiples of ample classes are ample. -/
theorem nsmul_mem_ample {x : N.carrier} (hx : x ∈ N.ample) {k : ℕ} (hk : 0 < k) :
    k • x ∈ N.ample := by
  obtain ⟨L, hL, hL', rfl⟩ := hx
  exact ⟨L.tensorPower k, StatementNotions.isInvertible_tensorPower hL k,
    (StatementNotions.isAmple_tensorPower_iff hL hk).2 hL', classOf_tensorPower N hL k _⟩

/-- The ample classes are closed under addition. -/
theorem add_mem_ample {x y : N.carrier} (hx : x ∈ N.ample) (hy : y ∈ N.ample) :
    x + y ∈ N.ample := by
  obtain ⟨L, hL, hL', rfl⟩ := hx
  obtain ⟨M, hM, hM', rfl⟩ := hy
  exact ⟨_, hL.tensorObj hM, ComplementaryLemmas.AmpleSheaf.isAmple_tensorObj hL' hM',
    N.classOf_tensorObj L M hL hM _⟩

/-- Positive rational multiples of polarizations are polarizations. -/
theorem isPolarization_smul {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) {q : ℚ} (hq : 0 < q) :
    N.IsPolarization (q • p) := by
  obtain ⟨n, hn, L, hL, h⟩ := hp
  refine ⟨q.den * n, Nat.mul_pos q.pos hn, q.num.toNat • L,
    nsmul_mem_ample N hL (by simpa using hq), ?_⟩
  have h1 : (q.num.toNat : ℚ) = q.den * q := by
    rw [mul_comm, Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_pos.2 hq).le]
  refine Eq.trans ?_ (map_nsmul (TensorProduct.mk ℤ ℚ N.carrier 1) q.num.toNat L).symm
  change _ = q.num.toNat • ((1 : ℚ) ⊗ₜ[ℤ] L)
  rw [← h, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, smul_smul, h1, Nat.cast_mul]
  congr 1
  ring

/-- Sums of polarizations are polarizations. -/
theorem isPolarization_add {p q : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p)
    (hq : N.IsPolarization q) : N.IsPolarization (p + q) := by
  obtain ⟨m, hm, L, hL, h⟩ := hp
  obtain ⟨n, hn, M, hM, h'⟩ := hq
  refine ⟨m * n, Nat.mul_pos hm hn, n • L + m • M,
    add_mem_ample N (nsmul_mem_ample N hL hn) (nsmul_mem_ample N hM hm), ?_⟩
  have e : (1 : ℚ) ⊗ₜ[ℤ] (n • L + m • M) = n • ((1 : ℚ) ⊗ₜ[ℤ] L) + m • ((1 : ℚ) ⊗ₜ[ℤ] M) := by
    let j := TensorProduct.mk ℤ ℚ N.carrier 1
    change j _ = n • j L + m • j M
    rw [map_add, map_nsmul, map_nsmul]
  rw [e, ← h, ← h', smul_add, mul_smul, mul_smul, smul_comm m n p]

/-- The sign of `φ_L`: for `L` ample the sheaf `(1, φ_L)^*P` is ample. -/
theorem isAmple_pullback_graph {L : A.toOver.left.Modules} (hL : L.IsInvertible)
    (hL' : StatementNotions.IsAmple L) : StatementNotions.IsAmple ((Scheme.Modules.pullback
      (lift (𝟙 A.toOver) (N.toHom (N.classOf (.mk L hL))).hom).left).obj N.poincare.bundle.1) :=
  ComplementaryLemmas.NeronSeveri.isAmple_pullback_lift N.isTensorLaw (N.isPolarizationHom L hL) hL'

/-- Zero is not a polarization, unless `A` is a point. -/
theorem not_isPolarization_zero [Nontrivial A.toOver.left] : ¬ N.IsPolarization 0 := by
  rintro ⟨n, hn, L, hL, h⟩
  rw [smul_zero] at h
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] L = (1 : ℚ) ⊗ₜ[ℤ] (0 : N.carrier) := by rw [← h, TensorProduct.tmul_zero]
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors ℤ)
    (f := TensorProduct.mk ℤ ℚ N.carrier 1) h1
  have h2 : (c.1.natAbs : ℕ) • L = 0 := by
    rw [natAbs_nsmul_eq_zero]
    exact hc.trans (smul_zero c)
  obtain ⟨M, hM, hM', h3⟩ := nsmul_mem_ample N hL (Int.natAbs_pos.2 (nonZeroDivisors.ne_zero c.2))
  rw [h2] at h3
  have h4 := isAmple_pullback_graph N hM hM'
  have h5 : (N.toHom (N.classOf (.mk M hM))).hom = (N.toHom (N.classOf (.mk M hM))).hom⁻¹ := by
    rw [h3, map_zero]
    exact inv_one.symm
  rw [h5] at h4
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.toOver.hom
  exact not_subsingleton A.toOver.left
    (ComplementaryLemmas.NeronSeveri.subsingleton_of_isAmple_pullback_lift_inv N.isTensorLaw
      (N.isPolarizationHom M hM) hM' h4)

/-- If `p` is a polarization, `-p` is not, unless `A` is a point. -/
theorem not_isPolarization_neg [Nontrivial A.toOver.left] {p : ℚ ⊗[ℤ] N.carrier}
    (hp : N.IsPolarization p) : ¬ N.IsPolarization (-p) := fun h =>
  not_isPolarization_zero N (by
    rw [← add_neg_cancel p]
    exact isPolarization_add N hp h)

/-- Every elliptic curve over an algebraically closed field of characteristic zero has an effective
polarization. -/
theorem exists_isEffectivePolarization_ellipticCurve [IsAlgClosed K] [CharZero K]
    (W : WeierstrassCurve.Projective K) [W.IsElliptic] :
    Nontrivial (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W).toOver.left ∧
      ∃ (N : NeronSeveri (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W)) (L : N.carrier),
        N.IsEffectivePolarization L := by
  obtain ⟨N⟩ := nonempty_neronSeveri (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W)
  obtain ⟨L, hL⟩ := ComplementaryLemmas.NeronSeveri.exists_isAmple_ellipticCurve ℚ W
  exact ⟨ComplementaryLemmas.NeronSeveri.nontrivial_ellipticCurve ℚ W, N, N.classOf (.mk L hL.1), 1,
    one_pos, L, hL.1, hL, (one_nsmul _).symm⟩

/-- An ample class is a polarization (`n = 1`). -/
theorem isPolarization_tmul_of_mem {L : N.carrier} (hL : L ∈ N.ample) :
    N.IsPolarization ((1 : ℚ) ⊗ₜ L) :=
  ⟨1, one_pos, L, hL, one_smul _ _⟩

/-- An effective polarization is a polarization: only a positive multiple need be ample. -/
theorem isPolarization_tmul_of_isEffectivePolarization {L : N.carrier}
    (hL : N.IsEffectivePolarization L) : N.IsPolarization ((1 : ℚ) ⊗ₜ L) := by
  obtain ⟨n, hn, h⟩ := hL
  exact ⟨n, hn, n • L, h, (map_nsmul (TensorProduct.mk ℤ ℚ N.carrier 1) n L).symm⟩

/-- Polarizations with the same homogeneous class lie on the same ray of `NS(A) ⊗ ℚ`. -/
theorem sameRay_of_homogeneous_mk_eq {p p' : {p // N.IsPolarization p}}
    (h : (Quotient.mk N.homogeneousSetoid p : N.HomogeneousPolarization) = Quotient.mk _ p') :
    SameRay ℚ p.1 p'.1 := by
  obtain ⟨q, hq, hp'⟩ := Quotient.exact h
  rw [hp']
  exact SameRay.sameRay_pos_smul_right p.1 hq

/-- Degenerate case: on the zero abelian variety every `p ∈ NS(A) ⊗ ℚ`, `0` included, is a
polarization (there `0 : A → A^∨` is an isogeny). -/
theorem isPolarization_zeroDatum (p : ℚ ⊗[ℤ] zeroDatum.carrier) : zeroDatum.IsPolarization p :=
  ComplementaryLemmas.NeronSeveriPoint.isPolarization ℚ p

/-- Degenerate case: the zero abelian variety has exactly one homogeneous polarization. -/
theorem homogeneousPolarization_zeroDatum :
    Nonempty zeroDatum.HomogeneousPolarization ∧
      Subsingleton zeroDatum.HomogeneousPolarization := by
  have h0 := ComplementaryLemmas.NeronSeveriPoint.eq_zero ℚ
  have hall := isPolarization_zeroDatum
  refine ⟨⟨Quotient.mk _ ⟨0, hall 0⟩⟩, ⟨fun x y => ?_⟩⟩
  change Quotient zeroDatum.homogeneousSetoid at x y
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound ⟨1, one_pos, (h0 _).trans (h0 _).symm⟩

/-- The Rosati involution fixes the identity, `1† = 1`. -/
theorem rosatiOf_one (l : A ⟶ N.dual) [IsIso l] : N.rosatiOf l 1 = 1 := by
  rw [rosatiOf, map_one, MulOpposite.unop_one, End.one_def, Category.id_comp, IsIso.hom_inv_id]
  rfl

/-- The Rosati involution reverses products: `(uv)† = v† u†`. -/
theorem rosatiOf_mul (l : A ⟶ N.dual) [IsIso l] (u v : End A) :
    N.rosatiOf l (u * v) = N.rosatiOf l v * N.rosatiOf l u := by
  simp only [rosatiOf, map_mul, MulOpposite.unop_mul]
  simp only [End.mul_def, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Agreement: for `F = ℚ` acting through `ℚ → End⁰(A)`, `NS^ρ(A)` is all of `NS(A)`. -/
theorem rhoSubgroup_algebraMap : N.rhoSubgroup (algebraMap ℚ (End A)) = ⊤ := by
  refine eq_top_iff.2 fun L _ => ?_
  change ∀ f : ℚ, _
  intro f
  rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  simp only [Algebra.algebraMap_eq_smul_one, End.one_def]
  have h₁ := Linear.smul_comp A A N.dual f (𝟙 A) (N.homQ ((1 : ℚ) ⊗ₜ L))
  have h₂ := Linear.comp_smul A N.dual N.dual (N.homQ ((1 : ℚ) ⊗ₜ L)) f (𝟙 N.dual)
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  exact h₁.trans h₂.symm

/-- Restricting `ρ` along `g : F' → F` keeps `NS^ρ(A)` inside `NS^{ρ ∘ g}(A)`. -/
theorem rhoSubgroup_le_comp {F F' : Type*} [CommRing F] [CommRing F'] (ρ : F →+* End A)
    (g : F' →+* F) : N.rhoSubgroup ρ ≤ N.rhoSubgroup (ρ.comp g) :=
  fun _ hL _ => hL _

/-- `(1 ⊗ L)' = φ_L`. -/
theorem homQ_tmul (L : N.carrier) :
    N.homQ ((1 : ℚ) ⊗ₜ[ℤ] L) = ((1 : ℚ) ⊗ₜ[ℤ] N.toHom L : A ⟶ N.dual) := by
  unfold NeronSeveri.homQ
  exact LinearMap.baseChange_tmul _ _ _

/-- For a polarization `L`, `L ∈ NS^ρ(A)` iff the Rosati involution of `L` fixes `ρ(F)`. -/
theorem mem_rhoSubgroup_iff_rosati {F : Type*} [CommRing F] (ρ : F →+* End A)
    {L : N.carrier} (hL : N.IsPolarization ((1 : ℚ) ⊗ₜ L)) :
    L ∈ N.rhoSubgroup ρ ↔ ∀ f, N.rosati hL (ρ f) = ρ f := by
  have := ComplementaryLemmas.isIso_homQ N hL
  refine forall_congr' fun f => ?_
  rw [rosati, rosatiOf, ← Category.assoc, IsIso.comp_inv_eq, eq_comm]

/-- `p' = n⁻¹ φ_L` for `n p = 1 ⊗ L`. -/
theorem homQ_eq_of {p : ℚ ⊗[ℤ] N.carrier} {n : ℕ} (hn : 0 < n) {L : N.carrier}
    (h : n • p = (1 : ℚ) ⊗ₜ[ℤ] L) :
    N.homQ p = (n : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] N.toHom L : A ⟶ N.dual) := by
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← homQ_tmul, ← h, ← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_smul, inv_mul_cancel₀ hn',
    one_smul]

/-- A nonzero rational multiple of an isomorphism up to isogeny is one. -/
theorem isIso_smul {X Y : IsogenyCategory K ℚ} (f : X ⟶ Y) [IsIso f] {c : ℚ} (hc : c ≠ 0) :
    IsIso (c • f) :=
  ⟨⟨c⁻¹ • inv f, by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul, IsIso.hom_inv_id], by rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, IsIso.inv_hom_id]⟩⟩

/-- `λ†` is unchanged when `λ` is rescaled by `c ∈ ℚ^×`. -/
theorem rosatiOf_smul {l l' : A ⟶ N.dual} [IsIso l] [IsIso l'] {c : ℚ} (hc : c ≠ 0)
    (h : l' = c • l) (u : End A) : N.rosatiOf l' u = N.rosatiOf l u := by
  subst h
  have : IsIso (c • l) := isIso_smul l hc
  have hinv : inv (c • l) = c⁻¹ • inv l :=
    IsIso.inv_eq_of_hom_inv_id (by rw [Linear.smul_comp, Linear.comp_smul, smul_smul,
      mul_inv_cancel₀ hc, one_smul, IsIso.hom_inv_id])
  rw [rosatiOf, rosatiOf, hinv, Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- `u†` depends only on the homogeneous polarization `p^*`: polarizations with the same class
in `N.HomogeneousPolarization` have the same Rosati involution. -/
theorem rosati_eq_of_homogeneous_mk_eq {p p' : {p // N.IsPolarization p}}
    (h : (Quotient.mk N.homogeneousSetoid p : N.HomogeneousPolarization) = Quotient.mk _ p')
    (u : End A) : N.rosati p.2 u = N.rosati p'.2 u := by
  obtain ⟨q, hq, hp'⟩ := Quotient.exact h
  have := ComplementaryLemmas.isIso_homQ N p.2
  have := ComplementaryLemmas.isIso_homQ N p'.2
  exact (rosatiOf_smul N hq.ne' (by rw [hp', map_smul]) u).symm

/-- On the centralizer of `ρ(F)`, `(ρ(f) ≫ λ)† = λ†` for a unit `f` and `λ` `ρ`-compatible. -/
theorem rosatiOf_comp_unit {F : Type*} [CommRing F] (ρ : F →+* End A) (l : A ⟶ N.dual) [IsIso l]
    (hl : N.IsRhoCompatible ρ l) (f : Fˣ) [IsIso (ρ f)] (u : End A) (hu : ρ f * u = u * ρ f)
    [IsIso (ρ f ≫ l)] : N.rosatiOf (ρ f ≫ l) u = N.rosatiOf l u := by
  have hc : ρ f ≫ l = l ≫ (N.dualEnd (ρ f)).unop := hl f
  have hc' : (N.dualEnd (ρ f)).unop ≫ inv l = inv l ≫ ρ f := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← hc, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hdu : (N.dualEnd (ρ f)).unop ≫ (N.dualEnd u).unop =
      (N.dualEnd u).unop ≫ (N.dualEnd (ρ f)).unop := by
    have := congrArg (fun x => (N.dualEnd x).unop) hu
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, End.mul_def,
      End.mul_def] at this
    exact this
  rw [rosatiOf, rosatiOf, IsIso.inv_comp]
  calc (ρ f ≫ l) ≫ (N.dualEnd u).unop ≫ inv l ≫ inv (ρ f)
      = l ≫ ((N.dualEnd (ρ f)).unop ≫ (N.dualEnd u).unop) ≫ inv l ≫ inv (ρ f) := by
        rw [hc]; simp only [Category.assoc]
    _ = l ≫ (N.dualEnd u).unop ≫ ((N.dualEnd (ρ f)).unop ≫ inv l) ≫ inv (ρ f) := by
        rw [hdu]; simp only [Category.assoc]
    _ = l ≫ (N.dualEnd u).unop ≫ inv l := by
        rw [hc']; simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- Rosati-centralizer clause: on the centralizer of `F` in `End⁰(A)`, the Rosati involution of a
polarization depends only on its weak class. -/
theorem rosati_eq_of_weak_mk_eq {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {ρ : F →+* End A}
    {p p' : {p // N.IsPolarization p ∧ N.IsRhoCompatible ρ (N.homQ p)}}
    (h : (Quotient.mk (N.weakSetoid ρ) p : N.WeakPolarization ρ) = Quotient.mk _ p')
    {u : End A} (hu : ∀ f : F, ρ f * u = u * ρ f) : N.rosati p.2.1 u = N.rosati p'.2.1 u := by
  obtain ⟨f, -, hf⟩ := Quotient.exact h
  have := ComplementaryLemmas.isIso_homQ N p.2.1
  have := ComplementaryLemmas.isIso_homQ N p'.2.1
  have h1 : ρ f ≫ ρ ↑f⁻¹ = 𝟙 A := by
    rw [← End.mul_def, ← map_mul, Units.inv_mul, map_one, End.one_def]
  have h2 : ρ ↑f⁻¹ ≫ ρ f = 𝟙 A := by
    rw [← End.mul_def, ← map_mul, Units.mul_inv, map_one, End.one_def]
  have : IsIso (ρ f) := ⟨⟨_, h1, h2⟩⟩
  have : IsIso (ρ f ≫ N.homQ p.1) := hf ▸ ComplementaryLemmas.isIso_homQ N p'.2.1
  rw [rosati, rosati, rosatiOf_smul N one_ne_zero (hf.trans (one_smul ℚ _).symm) u]
  exact (rosatiOf_comp_unit N ρ _ p.2.2 f u (hu f)).symm

/-- Agreement with homogeneous polarizations for `F = ℚ`: rescaling by `q > 0` keeps the weak
class. -/
theorem weak_mk_eq_of_smul
    {p p' : {p // N.IsPolarization p ∧ N.IsRhoCompatible (algebraMap ℚ (End A)) (N.homQ p)}}
    {q : ℚ} (hq : 0 < q) (h : p'.1 = q • p.1) :
    (Quotient.mk (N.weakSetoid _) p : N.WeakPolarization (algebraMap ℚ (End A))) =
      Quotient.mk _ p' :=
  Quotient.sound ⟨Units.mk0 q hq.ne', fun σ => by
    simp only [Units.val_mk0, eq_ratCast σ, Rat.cast_pos]; exact hq, by
    have h₁ := Linear.smul_comp A A N.dual q (𝟙 A) (N.homQ p.1)
    rw [Category.id_comp] at h₁
    rw [h, map_smul, Units.val_mk0, Algebra.algebraMap_eq_smul_one, End.one_def]
    exact h₁.symm⟩

/-- `V_f B = 0` when `B` has at most one geometric point. -/
theorem subsingleton_rationalAdelicTateModule_of (K : Type u) [Field K] (B : Over (Spec (.of K)))
    [GrpObj B] [IsCommMonObj B] (h : ∀ f g : geometricPointOver K ⟶ B, f = g) :
    Subsingleton (rationalAdelicTateModule B) := by
  have : Subsingleton (Additive (adelicTateModule B)) :=
    ⟨fun a b => Additive.toMul.injective (Subtype.ext (funext fun _ => h _ _))⟩
  have h0 : ∀ v : rationalAdelicTateModule B, v = 0 := fun v => by
    induction v using TensorProduct.induction_on with
    | zero => rfl
    | tmul q x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
    | add v w hv hw => rw [hv, hw, add_zero]
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- The rational adelic Tate module of the zero abelian variety is zero. -/
instance subsingleton_rationalAdelicTateModule_zero (K : Type u) [Field K] :
    Subsingleton (rationalAdelicTateModule (zero K ℚ).toOver) :=
  subsingleton_rationalAdelicTateModule_of K _ fun _ _ =>
    CartesianMonoidalCategory.toUnit_unique _ _

/-- `V(1 ⊗ f) = V(f)` for a homomorphism `f`. -/
theorem tateMap_tmul_one {X Y : IsogenyCategory K ℚ} (f : HomGroup X.toOver Y.toOver) :
    IsogenyCategory.tateMap ((1 : ℚ) ⊗ₜ[ℤ] f : X ⟶ Y) = HomGroup.tateMap f := by
  change (1 : ℚ) • HomGroup.tateMap f = _
  exact one_smul ℚ _

/-- There is exactly one Weil pairing. -/
theorem nonempty_unique_weilPairing : Nonempty (Unique N.WeilPairing) :=
  ⟨inferInstance⟩

/-- The negative of the Weil pairing is not the Weil pairing, unless `A = 0`. -/
theorem toLinearMap_ne_neg [IsAlgClosed K] [CharZero K]
    [Nontrivial (rationalAdelicTateModule A.toOver)] (e e' : N.WeilPairing) :
    e'.toLinearMap ≠ -e.toLinearMap := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : rationalAdelicTateModule A.toOver)
  refine hx (ComplementaryLemmas.WeilPairing.separatingLeft_toLinearMap N e x fun y => ?_)
  have h1 := LinearMap.congr_fun₂ h x y
  rw [Subsingleton.elim e' e, LinearMap.neg_apply, LinearMap.neg_apply] at h1
  have h2 : (2 : ℚ) • e.toLinearMap x y = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- The Weil pairing of an elliptic curve is not zero. -/
theorem toLinearMap_ne_zero [IsAlgClosed K] [CharZero K] (W : WeierstrassCurve.Projective K)
    [W.IsElliptic] (N : NeronSeveri (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W))
    (e : N.WeilPairing) : e.toLinearMap ≠ 0 := by
  have := ComplementaryLemmas.NeronSeveri.nontrivial_rationalAdelicTateModule_ellipticCurve ℚ W
  obtain ⟨x, hx⟩ := exists_ne (0 : rationalAdelicTateModule
    (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ W).toOver)
  exact fun h => hx (ComplementaryLemmas.WeilPairing.separatingLeft_toLinearMap N e x fun y => by
    rw [h]
    rfl)

/-- The Rosati involution of a polarization `p` is the adjoint for the form of `p`:
`ψ_p(ux, y) = ψ_p(x, u†y)`. -/
theorem polarizationForm_rosati (e : N.WeilPairing) {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p)
    (u : End A) (x y : rationalAdelicTateModule A.toOver) :
    N.polarizationForm e p (IsogenyCategory.tateMap u x) y =
      N.polarizationForm e p x (IsogenyCategory.tateMap (N.rosati hp u) y) := by
  have := ComplementaryLemmas.isIso_homQ N hp
  have h : N.rosati hp u ≫ N.homQ p = N.homQ p ≫ (N.dualEnd u).unop := by
    rw [rosati, rosatiOf, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h' := (tateMap_comp _ _).symm.trans ((congrArg _ h.symm).trans (tateMap_comp _ _))
  exact (ComplementaryLemmas.WeilPairing.toLinearMap_dualEnd N e u x _).trans
    (congrArg (e.toLinearMap x) (LinearMap.congr_fun h' y))

variable (e : N.WeilPairing)

/-- The polarization form is additive in the class: `ψ_{p + q} = ψ_p + ψ_q`. -/
theorem polarizationForm_add (p q : ℚ ⊗[ℤ] N.carrier) :
    N.polarizationForm e (p + q) = N.polarizationForm e p + N.polarizationForm e q := by
  refine LinearMap.ext₂ fun x y => ?_
  simp only [polarizationForm, map_add, LinearMap.compl₂_apply, LinearMap.add_apply]

/-- `ψ_{c p} = c ψ_p` for `c ∈ ℚ`. -/
theorem polarizationForm_smul (c : ℚ) (p : ℚ ⊗[ℤ] N.carrier) :
    N.polarizationForm e (c • p) = c • N.polarizationForm e p := by
  refine LinearMap.ext₂ fun x y => ?_
  have h := map_rat_smul (IsogenyCategory.tateMap (A := A) (B := N.dual)) c (N.homQ p)
  simp only [polarizationForm, map_smul, h, LinearMap.compl₂_apply, LinearMap.smul_apply]

end AlgebraicGeometry.NeronSeveri.Sanity

namespace AlgebraicGeometry.IsogenyCategory.HodgeStructureH1.Sanity

open MonObj

variable {A : IsogenyCategory ℂ ℚ} (d : A.HodgeStructureH1)

/-- The Hodge structure of `H₁(A, ℚ)` has the type `{(-1, 0), (0, -1)}`, not that of `H¹`. -/
theorem type_subset : d.hodge.type ⊆ {(-1, 0), (0, -1)} := fun pq h =>
  SiegelHodgeStructureSanity.hodgeStructureH1_type_subset d.uniformization.torus
    fun h' : d.uniformization.torus.hodgeStructureH1.component pq = ⊥ => h (by
      change Submodule.comap _ (d.uniformization.torus.hodgeStructureH1.component pq) = ⊥
      rw [h']
      exact LinearMap.ker_eq_bot.2 (LinearEquiv.injective _))

/-- For every exponential map of `A` there is exactly one such datum. -/
theorem existsUnique (E : ExponentialUniformization A.toOver) :
    ∃! d : A.HodgeStructureH1, d.uniformization = E :=
  ComplementaryLemmas.Homology.existsUnique_hodgeStructureH1 E

/-- The Hodge structure of `H₁(A, ℚ)` is determined by `A`, with the action of `End⁰(A)` and the map
to `V_f A`. -/
theorem exists_linearEquiv (d' : A.HodgeStructureH1) :
    ∃ i : d.H1 ≃ₗ[ℚ] d'.H1, (∀ h, d'.comparison (i h) = d.comparison h) ∧
      (∀ u h, i (d.endAction u h) = d'.endAction u (i h)) ∧
      ∀ pq x, x ∈ d.hodge.component pq ↔ i.baseChange ℚ ℂ _ _ x ∈ d'.hodge.component pq :=
  ComplementaryLemmas.Homology.exists_linearEquiv d d'

/-- For a complex torus `V/Λ` the map `(ℚ ⊗ Λ) ⊗ ℂ → V` has no kernel in the part of type `(-1, 0)`:
its kernel is the part of type `(0, -1)`. -/
theorem eq_zero_of_mem_component (X : ComplexTorus.{0}) {x : ℂ ⊗[ℚ] (ℚ ⊗[ℤ] X.L)}
    (hx : x ∈ (ComplementaryLemmas.rationalHodgeStructure X.hodgeStructureH1).component (-1, 0))
    (h : X.L.subtype.liftBaseChange ℂ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ X.L x) = 0) : x = 0 :=
  (LinearEquiv.map_eq_zero_iff _).1
    (SiegelHodgeStructureSanity.eq_zero_of_mem_component_of_liftBaseChange_eq_zero X hx h)

/-- `V^{-1,0}` is the tangent space of `A`, with `H₁(f)` acting as the differential of `f`. (For the
complex conjugate Hodge structure it would be the conjugate space.) -/
theorem exists_component_linearEquiv :
    ∃ i : d.hodge.component (-1, 0) ≃ₗ[ℂ] Additive (tangentSpace A.toOver),
      ∀ (f : HomGroup A.toOver A.toOver) (x y : d.hodge.component (-1, 0)),
        (d.endAction ((1 : ℚ) ⊗ₜ[ℤ] f : End A)).baseChange ℂ x.1 = y.1 →
          i y = .ofMul (tangentRep f.hom (i x).toMul) :=
  ⟨ComplementaryLemmas.Homology.componentEquiv d, ComplementaryLemmas.Homology.componentEquiv_endAction d⟩

/-- The elliptic curve of a lattice `ℤω₁ + ℤω₂` in `ℂ` has `H₁ = ℚω₁ + ℚω₂`, and the part of type
`(0, -1)` is given by `αω₁ + βω₂ = 0` in `ℂ`. -/
theorem exists_ellipticCurve (L : PeriodPair) :
    ∃ (d : (ComplementaryLemmas.NeronSeveri.ellipticCurve ℚ
        (ComplementaryLemmas.EllipticUniformization.curve L)).HodgeStructureH1)
      (b : Module.Basis (Fin 2) ℚ d.H1), ∀ α β : ℂ,
        α ⊗ₜ b 0 + β ⊗ₜ b 1 ∈ d.hodge.component (0, -1) ↔ α * L.ω₁ + β * L.ω₂ = 0 := by
  let E := ComplementaryLemmas.EllipticUniformization.uniformization L ℚ
  let b := ComplementaryLemmas.EllipticUniformization.homologyBasis L ℚ
  refine ⟨ComplementaryLemmas.Homology.hodgeStructureH1 E, b.baseChange ℚ, fun α β => ?_⟩
  have h (x : ℂ ⊗[ℤ] E.torus.L) : x ∈ E.torus.hodgeStructureH1.component (0, -1) ↔
      E.torus.L.subtype.liftBaseChange ℂ x = 0 := by
    simp [ComplexTorus.hodgeStructureH1]
  have hb (i : Fin 2) (z : ℂ) : E.torus.L.subtype.liftBaseChange ℂ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ E.torus.L
        (z ⊗ₜ b.baseChange ℚ i)) = z • (b i).1 := by
    rw [Module.Basis.baseChange_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      one_smul]
    rfl
  have h' := (map_add (E.torus.L.subtype.liftBaseChange ℂ ∘ₗ
    (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℂ ℂ E.torus.L).toLinearMap)
      (α ⊗ₜ b.baseChange ℚ 0) (β ⊗ₜ b.baseChange ℚ 1)).trans (congrArg₂ (· + ·) (hb 0 α) (hb 1 β))
  exact (h _).trans (Iff.of_eq (congrArg (· = 0) (h'.trans (congrArg₂ (α * · + β * ·)
    L.latticeBasis_zero L.latticeBasis_one))))

/-- `ℚ ⊗ Λ = 0` for a torus of dimension zero. -/
theorem subsingleton_rationalLattice (X : ComplexTorus.{0}) [Subsingleton X.V] :
    Subsingleton (ℚ ⊗[ℤ] X.L) :=
  have h (x : ℚ ⊗[ℤ] X.L) : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul q v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  ⟨fun x y => (h x).trans (h y).symm⟩

/-- The zero abelian variety has `H₁(A, ℚ) = 0`. -/
theorem subsingleton_H1_zero (d : (IsogenyCategory.Sanity.zero ℂ ℚ).HodgeStructureH1) :
    Subsingleton d.H1 :=
  have : Subsingleton d.uniformization.torus.V :=
    SiegelHodgeStructureSanity.subsingleton_lie_point d.uniformization
  subsingleton_rationalLattice _

/-- The zero abelian variety has the Hodge structure of `H₁ = 0`. -/
theorem nonempty_zero : Nonempty (IsogenyCategory.Sanity.zero ℂ ℚ).HodgeStructureH1 := by
  let A := IsogenyCategory.Sanity.zero ℂ ℚ
  have h₀ : Subsingleton (End A) := IsogenyCategory.Sanity.subsingleton_hom_zero A
  let E : ExponentialUniformization A.toOver :=
    SiegelHodgeStructureSanity.exponentialUniformizationPoint
  have : Subsingleton E.torus.V := SiegelHodgeStructureSanity.subsingleton_lie_point E
  have := subsingleton_rationalLattice E.torus
  exact ⟨{
    uniformization := E
    endAction :=
      { toFun _ := 1
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := Subsingleton.elim _ _
        map_add' _ _ := Subsingleton.elim _ _
        commutes' _ := Subsingleton.elim _ _ }
    comparison_endAction u h := by
      rw [Subsingleton.elim h 0, map_zero, map_zero, map_zero]
    map_component_endAction _ pq x hx := by
      change LinearMap.baseChange ℂ (1 : Module.End ℚ (ℚ ⊗[ℤ] E.torus.L)) x ∈ _
      rwa [LinearMap.baseChange_one] }⟩

end AlgebraicGeometry.IsogenyCategory.HodgeStructureH1.Sanity
