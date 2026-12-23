import Canon.AlgebraicGeometry.Shimura.CanonicalModel.Siegel
import Canon.AlgebraicGeometry.Shimura.Siegel.HodgeStructure.Sanity
import Canon.Lemmas.ComplementaryLemmas.Siegel.GaussTorus

noncomputable section

namespace AlgebraicGeometry.Sanity.Siegel

open CategoryTheory Limits TensorProduct MonoidalCategory
open LinearMap (BilinForm GeneralLinearGroup)
open LinearMap.BilinForm (similitudeGroup)
open ComplementaryLemmas.Siegel

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- The point `Spec ℂ`, the zero abelian variety over `ℂ`. -/
def pointAV : IsogenyCategory ℂ ℚ where
  toOver := 𝟙_ (Over (Spec (.of ℂ)))
  isProper := by change IsProper (𝟙 _); infer_instance
  geometricallyIntegral := by
    rw [geometricallyIntegral_iff, geometrically]
    intro L _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso (inst := inferInstanceAs (IsIso (𝟙 (Spec (.of ℂ)))))
    have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint L)⟩
    exact isIntegral_of_isOpenImmersion snd

instance subsingleton_endHom_pointAV : Subsingleton (EndHom pointAV.toOver) :=
  ⟨fun f g => EndHom.ext
    (CartesianMonoidalCategory.toUnit_unique (X := 𝟙_ (Over (Spec (.of ℂ)))) f.hom g.hom)⟩

instance subsingleton_endRat_pointAV : Subsingleton (EndRat pointAV.toOver) := by
  refine ⟨fun a b => ?_⟩
  have h0 : ∀ t : EndRat pointAV.toOver, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h0 a, h0 b]

/-- The zero ring homomorphism into a zero ring. -/
def toZeroRing (E S : Type) [Ring E] [Ring S] [Subsingleton S] : E →+* S where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

variable {E : Type} [Field E] [NumberField E]

/-- The torus `ℂ^g / ℤ[i]^g` with the form `Im Σ ū_k v_k` and the identity as level structure. -/
def gaussTriple (g : ℕ) : SiegelTriple (gaussForm g) where
  A := gaussTorus g
  s := gaussForm g
  isAlt := isAlt_gaussForm g
  isPolarization := (exists_gaussForm_real g).imp fun _ h => ⟨h.1, Or.inl h.2⟩
  level := LinearEquiv.refl _ _
  exists_multiplier := ⟨1, fun _ _ => (one_mul _).symm⟩

variable {V : Type} [AddCommGroup V] [Module ℚ V] {ψ : BilinForm ℚ V}

/-- The triple `(A, s, η ∘ g)` for `g ∈ GSp(ψ)(𝔸_f)`. -/
def translate (X : SiegelTriple ψ) (p : similitudeGroup (ψ.baseChange 𝔸f)) : SiegelTriple ψ where
  A := X.A
  s := X.s
  isAlt := X.isAlt
  isPolarization := X.isPolarization
  level := p.1.1.toLinearEquiv.trans X.level
  exists_multiplier := by
    obtain ⟨c, hc⟩ := X.exists_multiplier
    exact ⟨c * p.1.2, fun x y => (hc _ _).trans (by
      rw [Units.val_mul, mul_assoc]
      exact congrArg _ (p.2 x y))⟩

/-- The level structures on one polarized abelian variety are the translates of one of them by
`GSp(ψ)(𝔸_f)`. An automorphism of `V(𝔸_f)` that is no similitude of `ψ` does not give one. -/
theorem exists_level_iff (X : SiegelTriple ψ) (g : GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) :
    (∃ Y : SiegelTriple ψ, Y.A = X.A ∧ HEq Y.s X.s ∧
      HEq Y.level (g.toLinearEquiv.trans X.level)) ↔
      ∃ ν, (g, ν) ∈ similitudeGroup (ψ.baseChange 𝔸f) := by
  constructor
  · rintro ⟨⟨A, s, _, _, level, c', hc'⟩, hA, hs, hl⟩
    obtain ⟨B, t, _, _, level', c, hc⟩ := X
    obtain rfl : A = B := hA
    obtain rfl : s = t := eq_of_heq hs
    obtain rfl : level = g.toLinearEquiv.trans level' := eq_of_heq hl
    refine ⟨c⁻¹ * c', fun x y => ?_⟩
    have h := (hc _ _).symm.trans (hc' x y)
    rw [Units.val_mul, mul_assoc, ← h]
    exact (Units.inv_mul_cancel_left c _).symm
  · rintro ⟨ν, h⟩
    exact ⟨translate X ⟨(g, ν), h⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- The triple `(A, -s, η)`. -/
def neg (X : SiegelTriple ψ) : SiegelTriple ψ where
  A := X.A
  s := -X.s
  isAlt x := by rw [LinearMap.neg_apply, LinearMap.neg_apply, X.isAlt, neg_zero]
  isPolarization := by
    obtain ⟨E, hE, h⟩ := X.isPolarization
    refine ⟨-E, fun l m => ?_, ?_⟩
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, hE,
        Rat.cast_neg]
    · exact h.symm.imp
        (fun h => ⟨h.1, fun u v => congrArg Neg.neg (h.2.1 u v),
          fun u hu => neg_pos.2 (h.2.2 u hu)⟩)
        fun h => ⟨h.1, fun u v => congrArg Neg.neg (h.2.1 u v),
          fun u hu => neg_neg_iff_pos.2 (h.2.2 u hu)⟩
  level := X.level
  exists_multiplier := by
    obtain ⟨c, hc⟩ := X.exists_multiplier
    refine ⟨-c, fun x y => ?_⟩
    rw [SiegelHodgeStructureSanity.baseChange_neg_apply, hc, Units.val_neg, neg_mul]

/-- For every triple `(A, s, η)` there is one with `-s` for `s`. -/
theorem exists_neg (X : SiegelTriple ψ) : ∃ Y : SiegelTriple ψ, Y.A = X.A ∧ HEq Y.s (-X.s) :=
  ⟨neg X, rfl, HEq.rfl⟩

/-- The real form of a triple is alternating. -/
theorem real_alt (X : SiegelTriple ψ) {E : BilinForm ℝ X.A.V}
    (hE : ∀ l m : X.A.L, E l m = X.s (1 ⊗ₜ l) (1 ⊗ₜ m)) (u v : X.A.V) : E u v = -E v u := by
  have := eq_zero_of_lattice X.A (E := E + E.flip) (fun l m => by
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply, hE, hE,
      ← X.isAlt.neg_eq (1 ⊗ₜ m), Rat.cast_neg, neg_add_cancel]) u v
  exact eq_neg_of_add_eq_zero_left this

/-- The form `s` of a triple is nondegenerate. -/
theorem s_separating (X : SiegelTriple ψ) {h : ℚ ⊗[ℤ] X.A.L} (h0 : ∀ k, X.s h k = 0) : h = 0 := by
  obtain ⟨⟨l, n⟩, hn⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ X.A.L 1) h
  obtain ⟨E, hE, hJ⟩ := X.isPolarization
  have hs : X.s (1 ⊗ₜ l) = 0 := by
    rw [show (1 ⊗ₜ l : ℚ ⊗[ℤ] X.A.L) = n • h from hn.symm]
    refine LinearMap.ext fun k => ?_
    change X.s ((n : ℤ) • h) k = 0
    rw [map_zsmul, LinearMap.smul_apply, h0, smul_zero]
  have hEl : E l.1 = 0 := LinearMap.ext_on X.A.isFull.2 fun m hm => by
    rw [hE l ⟨m, hm⟩, hs]
    exact Rat.cast_zero
  have hl : l = 0 := by
    by_contra h
    have h : l.1 ≠ 0 := fun h' => h (Subtype.ext h')
    rcases hJ with hJ | hJ
    · exact (hJ.2.2 l.1 h).ne' (congrFun (congrArg DFunLike.coe hEl) _)
    · exact (hJ.2.2 l.1 h).ne (congrFun (congrArg DFunLike.coe hEl) _)
  rw [hl] at hn
  have : ((n : ℤ) : ℚ) • h = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact hn.trans (TensorProduct.tmul_zero _ _)
  exact (smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero n.2))

/-- The abelian variety of a triple is a polarizable torus. -/
theorem isPolarizable (X : SiegelTriple ψ) : X.A.IsPolarizable := by
  obtain ⟨E, hE, hJ⟩ := X.isPolarization
  have hA := real_alt X hE
  have hI (u v) : E (Complex.I • u) (Complex.I • v) = E u v := hJ.elim (·.2.1 u v) (·.2.1 u v)
  obtain ⟨N, hN, hs⟩ : ∃ N : ℤ, N ≠ 0 ∧ ∀ l ∈ X.A.L, ∀ m ∈ X.A.L, ∃ k : ℤ, N * E l m = k := by
    obtain ⟨r, e, -, he⟩ := X.A.isFull.1
    have heL (i) : e i ∈ X.A.L := he ▸ Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
      (Finset.univ.image fun p : Fin r × Fin r =>
        X.s (1 ⊗ₜ ⟨e p.1, heL p.1⟩) (1 ⊗ₜ ⟨e p.2, heL p.2⟩))
    refine ⟨b, nonZeroDivisors.ne_zero b.2, ?_⟩
    rw [← he]
    intro l hl m hm
    induction hl, hm using Submodule.span_induction₂ with
    | mem_mem l m hl hm =>
      obtain ⟨i, rfl⟩ := hl
      obtain ⟨j, rfl⟩ := hm
      obtain ⟨k, hk⟩ := hb _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))
      rw [hE ⟨e i, heL i⟩ ⟨e j, heL j⟩]
      refine ⟨k, ?_⟩
      have hk : (k : ℚ) = ((b : ℤ) : ℚ) * _ := hk.trans (zsmul_eq_mul _ _)
      exact_mod_cast hk.symm
    | zero_left m hm => exact ⟨0, by simp⟩
    | zero_right m hm => exact ⟨0, by simp⟩
    | add_left x y z _ _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨k', hk'⟩ := hy
      exact ⟨k + k', by rw [map_add, LinearMap.add_apply, mul_add, hk, hk', Int.cast_add]⟩
    | add_right x y z _ _ _ hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨k', hk'⟩ := hy
      exact ⟨k + k', by rw [map_add, mul_add, hk, hk', Int.cast_add]⟩
    | smul_left a x y _ _ h =>
      obtain ⟨k, hk⟩ := h
      exact ⟨a * k, by rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_mul, ← hk]; ring⟩
    | smul_right a x y _ _ h =>
      obtain ⟨k, hk⟩ := h
      exact ⟨a * k, by rw [map_zsmul, zsmul_eq_mul, Int.cast_mul, ← hk]; ring⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ∀ u, u ≠ 0 → 0 < ε * E (Complex.I • u) u := by
    rcases hJ with hJ | hJ
    · exact ⟨-1, fun u hu => by rw [hA, Int.cast_neg, Int.cast_one, neg_mul_neg, one_mul]
                                exact hJ.2.2 u hu⟩
    · exact ⟨1, fun u hu => by rw [hA, Int.cast_one, one_mul, neg_pos]; exact hJ.2.2 u hu⟩
  refine ⟨((ε * N ^ 2 : ℤ) : ℝ) • E, fun v => ?_, fun u hu v hv => ?_, fun u v => ?_,
    fun u hu => ?_⟩
  · change _ * E v v = 0
    rw [self_eq_neg.1 (hA v v), mul_zero]
  · obtain ⟨k, hk⟩ := hs u hu v hv
    refine ⟨ε * N * k, ?_⟩
    change _ * E u v = _
    push_cast
    rw [← hk]
    ring
  · change _ * E _ _ = _ * E u v
    rw [hI]
  · change 0 < _ * E _ _
    have := mul_pos (pow_pos (abs_pos.2 (Int.cast_ne_zero (α := ℝ).2 hN)) 2) (hε u hu)
    rw [sq_abs] at this
    push_cast
    linarith

/-- A rational vector is determined by its image over the finite adeles. -/
theorem one_tmul_injective : Function.Injective fun x : V => (1 : 𝔸f) ⊗ₜ[ℚ] x := by
  have := nontrivial_adeles
  exact Module.Flat.tensorProduct_mk_injective ℚ V 𝔸f

/-- Only nondegenerate forms `ψ` have triples. -/
theorem separating (X : SiegelTriple ψ) {x : V} (h : ∀ y, ψ x y = 0) : x = 0 := by
  obtain ⟨c, hc⟩ := X.exists_multiplier
  have h1 (y) : ψ.baseChange 𝔸f (1 ⊗ₜ x) y = 0 := by
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul a y => rw [BilinForm.baseChange_tmul, h, zero_smul]
    | add y z hy hz => rw [map_add, hy, hz, add_zero]
  have h2 (z) : X.s.baseChange 𝔸f (X.level (1 ⊗ₜ x)) z = 0 := by
    rw [← X.level.apply_symm_apply z, hc, h1, mul_zero]
  have : Module.Finite ℤ X.A.L := by
    obtain ⟨r, e, -, he⟩ := X.A.isFull.1
    exact Module.Finite.iff_fg.2 (he ▸ Submodule.fg_span (Set.finite_range e))
  let b := Module.finBasis ℚ (ℚ ⊗[ℤ] X.A.L)
  have hs : X.s.Nondegenerate := ⟨fun _ h => s_separating X h, fun _ h =>
    s_separating X fun k => by rw [← X.isAlt.neg_eq, h, neg_zero]⟩
  refine one_tmul_injective (X.level.injective ((Algebra.TensorProduct.basis 𝔸f b).ext_elem fun j =>
    ?_))
  have hc (k) : b.repr k j = X.s (X.s.dualBasis hs b j) k := LinearMap.congr_fun
    (f := b.coord j) (b.ext fun i => by
      rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply,
        LinearMap.BilinForm.apply_dualBasis_left]) k
  have h3 (w) : X.s.baseChange 𝔸f w (1 ⊗ₜ X.s.dualBasis hs b j) =
      -(Algebra.TensorProduct.basis 𝔸f b).repr w j := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => rw [map_add, LinearMap.add_apply, hw, hw', map_add, Finsupp.add_apply,
        neg_add]
    | tmul a k =>
      rw [BilinForm.baseChange_tmul, Algebra.TensorProduct.basis_repr_tmul, ← X.isAlt.neg_eq, ← hc,
        mul_one, neg_smul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
        Algebra.smul_def, mul_comm]
  dsimp only
  rw [tmul_zero, map_zero, map_zero, Finsupp.zero_apply, ← neg_eq_zero, ← h3, h2]

/-- Only alternating forms `ψ` have triples. -/
theorem isAlt (X : SiegelTriple ψ) : ψ.IsAlt := by
  intro x
  obtain ⟨c, hc⟩ := X.exists_multiplier
  have h1 (y z) : X.s.baseChange 𝔸f y z = -X.s.baseChange 𝔸f z y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => rw [map_add, LinearMap.add_apply, hy, hy', map_add, neg_add]
    | tmul a y =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add z z' hz hz' => rw [map_add, hz, hz', map_add, LinearMap.add_apply, neg_add]
      | tmul b z =>
        rw [BilinForm.baseChange_tmul, BilinForm.baseChange_tmul, ← X.isAlt.neg_eq, neg_smul,
          mul_comm]
  have h2 := h1 (X.level (1 ⊗ₜ x)) (X.level (1 ⊗ₜ x))
  rw [hc, BilinForm.baseChange_tmul, ← mul_neg, c.isUnit.mul_right_inj, mul_one, ← neg_smul] at h2
  have := nontrivial_adeles
  exact self_eq_neg.1 (smul_left_injective ℚ (one_ne_zero (α := 𝔸f)) h2)

/-- `σ(A, s, η ∘ g) = (σA, σs, σ ∘ η ∘ g)` for `g ∈ GSp(ψ)(𝔸_f)`: the action passes to the classes
`ηK`. -/
theorem isConjugate_translate {σ : ℂ ≃ₐ[ℚ] ℂ} {X Y : SiegelTriple ψ}
    (h : SiegelTriple.IsConjugate σ X Y) (p : similitudeGroup (ψ.baseChange 𝔸f)) :
    SiegelTriple.IsConjugate σ (translate X p) (translate Y p) := by
  obtain ⟨A, B, e, he, hl, hs⟩ := h
  exact ⟨A, B, e, he, fun x => hl (p.1.1.toLinearEquiv x), hs⟩

/-- `σ(A, -s, η) = (σA, -σs, σ ∘ η)`. -/
theorem isConjugate_neg {σ : ℂ ≃ₐ[ℚ] ℂ} {X Y : SiegelTriple ψ}
    (h : SiegelTriple.IsConjugate σ X Y) : SiegelTriple.IsConjugate σ (neg X) (neg Y) := by
  have hw (X : SiegelTriple ψ) (N n l l') :
      (neg X).weilPairing N n l l' = (X.weilPairing N n l l')⁻¹ := by
    unfold SiegelTriple.weilPairing
    rw [← Complex.exp_neg]
    congr 1
    change 2 * Real.pi * Complex.I * ((N * -X.s (1 ⊗ₜ l) (1 ⊗ₜ l') / n : ℚ) : ℂ) = _
    push_cast
    ring
  have hN (X : SiegelTriple ψ) (N : ℕ+) (h : ∀ a b : X.A.L, ∃ k : ℤ,
      N * (neg X).s (1 ⊗ₜ a) (1 ⊗ₜ b) = k) (a b : X.A.L) :
      ∃ k : ℤ, N * X.s (1 ⊗ₜ a) (1 ⊗ₜ b) = k := by
    obtain ⟨k, hk⟩ := h a b
    refine ⟨-k, ?_⟩
    rw [Int.cast_neg, ← hk]
    exact (neg_eq_iff_eq_neg.2 (mul_neg _ _)).symm
  obtain ⟨A, B, e, he, hl, hs⟩ := h
  refine ⟨A, B, e, he, hl, fun N n l l' m m' hX hY h h' => ?_⟩
  rw [hw, hw, map_inv₀, hs N n l l' m m' (hN X N hX) (hN Y N hY) h h']

/-- The abelian variety of a conjugate of `(A, s, η)` is the conjugate of `A`. -/
theorem isConjugate_nonempty_iso {σ : ℂ ≃ₐ[ℚ] ℂ} {X Y : SiegelTriple ψ}
    (h : SiegelTriple.IsConjugate σ X Y) : ∃ (A : Model X.A) (B : Model Y.A),
      Nonempty (B.toOver ≅ baseChange (σ : ℂ →+* ℂ) A.toOver) :=
  let ⟨A, B, e, _⟩ := h
  ⟨A, B, ⟨e⟩⟩

/-- A torus of dimension zero has one endomorphism. -/
theorem hom_eq_id {X : ComplexTorus.{0}} [Subsingleton X.V] (f : X ⟶ X) : f = 𝟙 X :=
  ComplexTorus.Hom.ext (funext fun x => QuotientAddGroup.induction_on (ComplexTorus.Hom.toFun f x)
    fun v => QuotientAddGroup.induction_on x fun w => congrArg _ (Subsingleton.elim v w))

instance subsingleton_gaussTorus : Subsingleton (gaussTorus 0).V :=
  inferInstanceAs (Subsingleton (Fin 0 → ℂ))

instance subsingleton_pointTorus : Subsingleton
    SiegelHodgeStructureSanity.exponentialUniformizationPoint.torus.V :=
  inferInstanceAs (Subsingleton (Fin 0 → ℂ))

/-- The abelian variety `Spec ℂ` is a model of the torus `ℂ⁰`. -/
def pointModel : Model (gaussTorus 0) where
  toOver := 𝟙_ (Over (Spec (.of ℂ)))
  isAbelianVariety := SiegelHodgeStructureSanity.isAbelianVariety_point
  unif := SiegelHodgeStructureSanity.exponentialUniformizationPoint
  iso :=
    { hom := ⟨fun _ => 0, 0, fun _ _ => Submodule.zero_mem _, fun _ => rfl⟩
      inv := ⟨fun _ => 0, 0, fun _ _ => Submodule.zero_mem _, fun _ => rfl⟩
      hom_inv_id := hom_eq_id _
      inv_hom_id := hom_eq_id _ }

/-- The complex point of `Spec ℂ` is conjugate to itself. -/
theorem isConjugatePoint_point (σ : ℂ ≃ₐ[ℚ] ℂ)
    (e : pointModel.toOver ≅ baseChange (σ : ℂ →+* ℂ) pointModel.toOver) (v w) :
    pointModel.IsConjugatePoint σ pointModel e v w := by
  have : Mono pointModel.toOver.hom := inferInstanceAs (Mono (𝟙 (Spec (.of ℂ))))
  refine (cancel_mono pointModel.toOver.hom).1 ?_
  have h (v) : (pointModel.point v).left ≫ pointModel.toOver.hom = 𝟙 _ :=
    Over.w (pointModel.point v)
  have he : e.hom.left ≫ pullback.snd pointModel.toOver.hom (Spec.map (CommRingCat.ofHom
    (σ : ℂ →+* ℂ))) = pointModel.toOver.hom := Over.w e.hom
  rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, reassoc_of% he,
    reassoc_of% h, h]
  exact (Category.comp_id _).symm

/-- Every `σ` takes the triple of dimension zero to itself. -/
theorem isConjugate_point (σ : ℂ ≃ₐ[ℚ] ℂ) :
    SiegelTriple.IsConjugate σ (gaussTriple 0) (gaussTriple 0) := by
  have hT : IsTerminal (baseChange (σ : ℂ →+* ℂ) pointModel.toOver) :=
    IsTerminal.isTerminalObj (Over.pullback _) _
      CartesianMonoidalCategory.isTerminalTensorUnit
  let e : pointModel.toOver ≅ baseChange (σ : ℂ →+* ℂ) pointModel.toOver :=
    CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso hT
  refine ⟨pointModel, pointModel, e, ⟨hT.hom_ext _ _, hT.hom_ext _ _⟩,
    fun _ _ _ _ _ _ => isConjugatePoint_point σ e _ _, fun N n l l' m m' _ _ _ _ => ?_⟩
  have h (l : (gaussTorus 0).L) : l = 0 :=
    Subtype.ext (Subsingleton.elim (α := (gaussTorus 0).V) _ _)
  have h0 (l l') : (gaussTriple 0).weilPairing N n l l' = 1 := by
    rw [SiegelTriple.weilPairing, show l = 0 from h l, tmul_zero, map_zero]
    simp
  rw [h0, h0, map_one]

/-- No chain of sets has a bijection `ξ` from the point to `Fin 2`: with `Q` constant at `PUnit`,
the category is empty (`ξ` must be an isomorphism, not any morphism). -/
theorem isEmpty_isogenyChainCategory_const :
    IsEmpty (IsogenyChainCategory (0 : ℕ) ((Functor.const (Type)).obj PUnit) (Fin 2)) := by
  refine ⟨fun X => ?_⟩
  have h : Nat.card PUnit = Nat.card (Fin 2) :=
    Nat.card_eq_of_bijective _ ((isIso_iff_bijective X.obj.hom).1 X.2)
  simp at h

/-- For `Q = 𝟭`, every object has `A_{j₀}` in bijection with `A° = Fin 2`. -/
theorem card_isogenyChainCategory_id (X : IsogenyChainCategory (0 : ℕ) (𝟭 (Type)) (Fin 2)) :
    Nat.card (X.obj.left.obj 0) = 2 := by
  have h : Nat.card (X.obj.left.obj 0) = Nat.card (Fin 2) :=
    Nat.card_eq_of_bijective _ ((isIso_iff_bijective X.obj.hom).1 X.2)
  rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `IsogenyChainCategory` is Mathlib's full subcategory of the costructured arrows `ξ` that are
isomorphisms. -/
theorem isogenyChainCategory_eq :
    IsogenyChainCategory (0 : ℕ) (𝟭 (Type)) (Fin 2) = ObjectProperty.FullSubcategory
      fun X : CostructuredArrow ((evaluation ℕ (Type)).obj 0 ⋙ 𝟭 _) (Fin 2) => IsIso X.hom :=
  rfl

end AlgebraicGeometry.Sanity.Siegel
