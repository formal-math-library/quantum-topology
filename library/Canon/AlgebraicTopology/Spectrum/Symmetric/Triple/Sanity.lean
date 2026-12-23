import Canon.AlgebraicTopology.Spectrum.Symmetric.Triple
import Canon.AlgebraicTopology.LoopSpace.GroupCompletion
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum.Sanity

universe u

open CategoryTheory MonoidalCategory Simplicial SSet.SymmetricRingSpectrum

noncomputable section

namespace TripleSanity

/-- `Gr(∗, x)`: the generator `η(x)` is not the unit (the reduction kills only the basepoint). -/
theorem reducedFreeGroup_eta_ne_point :
    (Pointed.reducedFreeGroup.{0}.η.app (Pointed.of false)).toFun true ≠
      (Pointed.reducedFreeGroup.{0}.obj (Pointed.of false)).point := by
  intro h
  change (PresentedGroup.of true : Pointed.ReducedFreeGroup (Pointed.of false)) = 1 at h
  have := congrArg (PresentedGroup.toGroup (f := fun b : Bool =>
    if b then Multiplicative.ofAdd (1 : ℤ) else 1) fun _ hr =>
      (congrArg _ (Set.mem_singleton_iff.1 hr)).trans FreeGroup.lift_apply_of) h
  simp only [PresentedGroup.toGroup.of, map_one, if_true] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- `J(∗, x)`: the generator `η(x)` is not the unit. -/
theorem james_eta_ne_point :
    (Pointed.james.{0}.η.app (Pointed.of false)).toFun true ≠
      (Pointed.james.{0}.obj (Pointed.of false)).point := by
  intro h
  change (PresentedMonoid.of _ true : Pointed.JamesConstruction (Pointed.of false)) = 1 at h
  have := congrArg (PresentedMonoid.lift (fun b : Bool =>
    if b then Multiplicative.ofAdd (1 : ℕ) else 1) fun a b hab => by
      obtain ⟨rfl, rfl⟩ := hab
      exact (FreeMonoid.lift_eval_of _ _).trans (map_one _).symm) h
  simp only [PresentedMonoid.lift_of, map_one, if_true] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- `I(B̃(∗, x))` for `B = ℤ`: the generator `η(x) = x` is nonzero (evaluate at `x = 1`). -/
theorem augmentationIdealTriple_eta_ne_point :
    ((Pointed.augmentationIdealTriple.{0} ℤ).η.app (Pointed.of false)).toFun true ≠
      ((Pointed.augmentationIdealTriple.{0} ℤ).obj (Pointed.of false)).point := by
  intro h
  have h' := congrArg Subtype.val h
  change (Ideal.Quotient.mk _ (MvPolynomial.X true) :
    Pointed.ReducedPolynomial ℤ (Pointed.of false)) = 0 at h'
  have := congrArg (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun b : Bool =>
    if b then (1 : ℤ) else 0) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
      simp only [MvPolynomial.aeval_eq_eval, map_mul, MvPolynomial.eval_X, Bool.false_eq_true,
        ↓reduceIte, zero_mul]) h'
  simp only [Ideal.Quotient.liftₐ_apply, MvPolynomial.coe_aeval_eq_eval, Ideal.Quotient.lift_mk,
    MvPolynomial.eval_X, ↓reduceIte, map_zero, one_ne_zero] at this

/-- `M₊ ∧ −` is reduced: it sends the zero map `K → ∗ → L` to the zero map. -/
theorem monoidSmash_reduced (M : Type u) [Monoid M] (K L : Pointed.{u})
    (y : (Pointed.monoidSmash M).obj K) :
    ((Pointed.monoidSmash M).map (⟨fun _ => L.point, rfl⟩ : K ⟶ L)).toFun y =
      ((Pointed.monoidSmash M).obj L).point :=
  Quot.inductionOn y fun _ => Quot.sound ⟨rfl, rfl⟩

/-- Schwede Example 3.43: in `M₊ ∧ R`, `μ((m, x), (m', y)) = (m m', μ(x, y))`. -/
theorem tripleMul_monoidSmash (M : Type u) [Monoid M] (R : SSet.SymmetricRingSpectrum.{u})
    (n m p : ℕ) (h : n + m = p) (k : SimplexCategoryᵒᵖ) (m₁ m₂ : M) (a : (R.R n).obj k)
    (b : (R.R m).obj k) :
    tripleMul (Pointed.monoidSmash M) (monoidSmash_reduced M) R n m p h k
      (Quot.mk _ (m₁, a) : Pointed.SmashPlus M (R.levelPt n k))
      (Quot.mk _ (m₂, b) : Pointed.SmashPlus M (R.levelPt m k)) =
      (Quot.mk _ (m₁ * m₂, (R.μ n m p h).app k ⟨a, b⟩) :
        Pointed.SmashPlus M (R.levelPt p k)) :=
  congrArg (Quot.mk _) (Prod.ext (by simp only [mul_one]) rfl)

/-- Evaluating the identity triple on `R` returns `R`. -/
theorem tripleEval_id (R : SSet.SymmetricRingSpectrum.{u}) :
    Nonempty (TripleEval (Monad.id Pointed.{u}) R) :=
  ⟨{ reduced := fun _ _ _ => rfl
     toRing := R
     level := fun _ _ => Equiv.refl _
     level_map := fun _ _ _ _ _ => rfl
     level_base := fun _ _ => rfl
     level_act := fun _ _ _ _ => rfl
     level_μ := fun _ _ _ _ _ _ _ => rfl
     level_ι₀ := fun _ => rfl
     level_ι₁ := fun _ _ => rfl }⟩

/-- Degenerate case: the monoid ring of the trivial monoid over `R` is `R`. -/
theorem monoidRing_punit (R : SSet.SymmetricRingSpectrum.{u}) :
    Nonempty (MonoidRing PUnit.{u + 1} R) :=
  ⟨{ reduced := monoidSmash_reduced PUnit.{u + 1}
     toRing := R
     level := fun _ _ =>
       { toFun := fun x => Quot.mk _ (PUnit.unit, x)
         invFun := Quot.lift Prod.snd fun _ _ hab => hab.1.trans hab.2.symm
         left_inv := fun _ => rfl
         right_inv := Quot.ind fun _ => rfl }
     level_map := fun _ _ _ _ _ => rfl
     level_base := fun _ _ => rfl
     level_act := fun _ _ _ _ => rfl
     level_μ := fun _ _ _ _ _ _ _ => rfl
     level_ι₀ := fun _ => rfl
     level_ι₁ := fun _ _ => rfl }⟩

/-- Degenerate case: the spherical monoid ring of the trivial monoid is the sphere spectrum. -/
theorem sphericalMonoidRing_punit : Nonempty (SphericalMonoidRing PUnit.{u + 1}) :=
  monoidRing_punit sphereSpectrum.{u}

/-- The basepoint of `R₀` is a zero of the monoid `R₀` (`μ₀,₀(∗, x) = ∗`). -/
theorem zerothMonoid_base_mul (R : SSet.SymmetricRingSpectrum.{u}) (k : SimplexCategoryᵒᵖ)
    (x : (R.R 0).obj k) :
    letI := R.zerothMonoid k
    (R.base 0).app k PUnit.unit * x = (R.base 0).app k PUnit.unit :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_left 0 0 0 rfl) k) ⟨PUnit.unit, x⟩

/-- Degenerate case: `Gr(∗)` is the trivial group. -/
theorem reducedFreeGroup_pt_subsingleton :
    Subsingleton (Pointed.reducedFreeGroup.{0}.obj (Pointed.of PUnit.unit)).X := by
  have htop : Subgroup.normalClosure {FreeGroup.of (Pointed.of PUnit.unit).point} = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of]
    refine le_trans (Subgroup.closure_mono ?_) Subgroup.closure_le_normalClosure
    rintro _ ⟨⟨⟩, rfl⟩
    rfl
  constructor
  intro a b
  change Pointed.ReducedFreeGroup (Pointed.of PUnit.unit) at a b
  induction a using PresentedGroup.induction_on with | H a => ?_
  induction b using PresentedGroup.induction_on with | H b => ?_
  rw [PresentedGroup.mk_eq_one_iff.2 (htop ▸ Subgroup.mem_top a),
    PresentedGroup.mk_eq_one_iff.2 (htop ▸ Subgroup.mem_top b)]

/-- Degenerate case: `J(∗)` is the trivial monoid. -/
theorem james_pt_subsingleton :
    Subsingleton (Pointed.james.{0}.obj (Pointed.of PUnit.unit)).X := by
  let c : Con (FreeMonoid PUnit) :=
    conGen fun a b => a = FreeMonoid.of (Pointed.of PUnit.unit).point ∧ b = 1
  have h1 : ∀ x : FreeMonoid PUnit, c x 1 := by
    intro x
    induction x using FreeMonoid.inductionOn' with
    | one => exact c.refl 1
    | of_mul u x ih =>
      have hu : c (FreeMonoid.of u) 1 := ConGen.Rel.of _ _ ⟨rfl, rfl⟩
      simpa only [mul_one] using c.mul hu ih
  constructor
  intro a b
  change c.Quotient at a b
  induction a using Con.induction_on with | H a => ?_
  induction b using Con.induction_on with | H b => ?_
  exact (Con.eq c).2 (c.trans (h1 a) (c.symm (h1 b)))

/-- Degenerate case: `I(B̃(∗)) = I(B) = 0`. -/
theorem augmentationIdealTriple_pt_subsingleton (B : Type) [CommRing B] :
    Subsingleton ((Pointed.augmentationIdealTriple B).obj (Pointed.of PUnit.unit)).X := by
  constructor
  have hX : ∀ q : MvPolynomial PUnit B,
      (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X (Pointed.of PUnit.unit).point}) q) =
        algebraMap B _ (MvPolynomial.constantCoeff q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.constantCoeff_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p n hp =>
      have : Ideal.Quotient.mk (Ideal.span {MvPolynomial.X (Pointed.of PUnit.unit).point})
          (MvPolynomial.X n : MvPolynomial PUnit B) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      simp only [map_mul, this, mul_zero, MvPolynomial.constantCoeff_X, map_zero]
  have key : ∀ z : Pointed.ReducedPolynomial B (Pointed.of PUnit.unit),
      CommAlgCat.Hom.hom (Pointed.reducedPolynomialAug B (Pointed.of PUnit.unit)) z = 0 →
        z = 0 := by
    intro z hz
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hX] at hz ⊢
    rw [AlgHom.commutes] at hz
    have hc : MvPolynomial.constantCoeff q = 0 := hz
    rw [hc, map_zero]
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  exact Subtype.ext ((key a ha).trans (key b hb).symm)

/-- Degenerate case: `Ã[∗] = A[∗]/A[∗] = 0`. -/
theorem reducedFreeModule_pt_subsingleton (A : Type) [Ring A] :
    Subsingleton ((Pointed.reducedFreeModule A).obj (Pointed.of PUnit.unit)).X := by
  constructor
  intro a b
  change Pointed.ReducedFreeModule A (Pointed.of PUnit.unit) at a b
  induction a using Submodule.Quotient.induction_on with | H a => ?_
  induction b using Submodule.Quotient.induction_on with | H b => ?_
  change (Submodule.Quotient.mk a : Pointed.ReducedFreeModule A (Pointed.of PUnit.unit)) =
    Submodule.Quotient.mk b
  rw [Submodule.Quotient.eq]
  exact ⟨(a - b) PUnit.unit, by
    ext
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.lsingle_apply, Finsupp.single_sub,
      PUnit.default_eq_unit, Finsupp.single_eq_same]⟩

/-- `J(K)` and Canon's `ReducedFreeMonoid k₀` are the same presented monoid. -/
def jamesConstructionMulEquiv (K : Pointed.{u}) :
    Pointed.JamesConstruction K ≃* ReducedFreeMonoid K.point :=
  { Equiv.refl _ with map_mul' := fun _ _ => rfl }

/-- `J(K) ≃* ReducedFreeMonoid k₀`, the identity on classes of words. -/
theorem jamesConstruction_equiv_reducedFreeMonoid (K : Pointed.{u}) :
    ∃ e : Pointed.JamesConstruction K ≃* ReducedFreeMonoid K.point,
      ∀ w : FreeMonoid K, e (PresentedMonoid.mk _ w) = PresentedMonoid.mk _ w :=
  ⟨jamesConstructionMulEquiv K, fun _ => rfl⟩

/-- `Gr(K)` and Canon's `PointedFreeGroup k₀` are the same presented group. -/
def reducedFreeGroupMulEquiv (K : Pointed.{u}) :
    Pointed.ReducedFreeGroup K ≃* PointedFreeGroup K.point :=
  { Equiv.refl _ with map_mul' := fun _ _ => rfl }

/-- `Gr(K) ≃* PointedFreeGroup k₀`, the identity on classes of reduced words. -/
theorem reducedFreeGroup_equiv_reducedFreeGroup (K : Pointed.{u}) :
    ∃ e : Pointed.ReducedFreeGroup K ≃* PointedFreeGroup K.point,
      ∀ w : FreeGroup K, e (PresentedGroup.mk _ w) = PresentedGroup.mk _ w :=
  ⟨reducedFreeGroupMulEquiv K, fun _ => rfl⟩

/-- Kleisli extension of the monad of an adjunction is `G` of the adjunct. -/
theorem toMonad_kleisli {C : Type*} {D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {K L : C} (f : K ⟶ G.obj (F.obj L)) :
    adj.toMonad.map f ≫ adj.toMonad.μ.app L = G.map ((adj.homEquiv _ _).symm f) := by
  rw [Adjunction.homEquiv_counit, G.map_comp]
  rfl

/-- Kleisli self-substitution `y ↦ y[x := y]` on the free algebra `T(∗, x)`. -/
def kleisliSq (T : Monad Pointed.{0}) (y : T.obj (Pointed.of false)) :
    T.obj (Pointed.of false) :=
  (T.μ.app _).toFun ((T.map (⟨fun b => if b then y else (T.obj (Pointed.of false)).point, rfl⟩ :
    Pointed.of false ⟶ T.obj (Pointed.of false))).toFun y)

/-- `Gr(∗, x)`: `y = x⁻¹ ≠ x` has Kleisli self-substitution `y[x := y] = x` (false for `J`). -/
theorem reducedFreeGroup_sq_root :
    ∃ y, y ≠ (Pointed.reducedFreeGroup.η.app (Pointed.of false)).toFun true ∧
      kleisliSq Pointed.reducedFreeGroup y =
        (Pointed.reducedFreeGroup.η.app (Pointed.of false)).toFun true := by
  let x : Pointed.ReducedFreeGroup (Pointed.of false) := PresentedGroup.of true
  refine ⟨(x⁻¹ : Pointed.ReducedFreeGroup (Pointed.of false)), fun h => ?_, ?_⟩
  · have := congrArg (PresentedGroup.toGroup (f := fun b : Bool =>
      if b then Multiplicative.ofAdd (1 : ℤ) else 1) fun _ hr =>
        (congrArg _ (Set.mem_singleton_iff.1 hr)).trans FreeGroup.lift_apply_of) h
    change _ = PresentedGroup.toGroup _ x at this
    simp only [x, map_inv, PresentedGroup.toGroup.of, if_true] at this
    exact absurd (congrArg Multiplicative.toAdd this) (by decide)
  · have k := congrArg (fun φ => Pointed.Hom.toFun φ (x⁻¹ : Pointed.ReducedFreeGroup _))
      (toMonad_kleisli Pointed.reducedFreeGroupAdj (L := Pointed.of false)
        ⟨fun b => if b then (x⁻¹ : Pointed.ReducedFreeGroup _) else
          (1 : Pointed.ReducedFreeGroup (Pointed.of false)), rfl⟩)
    refine k.trans ?_
    change PresentedGroup.toGroup (f := fun b : Bool => if b then x⁻¹ else 1) (fun _ hr =>
      (congrArg _ (Set.mem_singleton_iff.1 hr)).trans FreeGroup.lift_apply_of) x⁻¹ = x
    simp only [x, map_inv, PresentedGroup.toGroup.of, if_true, inv_inv]

/-- The number of non-base letters, `J(S⁰) → ℕ`. -/
def jamesCount : Pointed.JamesConstruction (Pointed.of false) →* Multiplicative ℕ :=
  PresentedMonoid.lift (fun b : Bool => if b then Multiplicative.ofAdd 1 else 1) fun a b hab => by
    obtain ⟨rfl, rfl⟩ := hab
    exact (FreeMonoid.lift_eval_of _ _).trans (map_one _).symm

/-- `J(∗, x)`: no `y ≠ x` has `y[x := y] = x`; `x` has no inverse (false for `Gr`). -/
theorem james_no_sq_root :
    ¬ ∃ y, y ≠ (Pointed.james.η.app (Pointed.of false)).toFun true ∧
      kleisliSq Pointed.james y = (Pointed.james.η.app (Pointed.of false)).toFun true := by
  rintro ⟨(y : Pointed.JamesConstruction (Pointed.of false)), hne, hy⟩
  let x : Pointed.JamesConstruction (Pointed.of false) := PresentedMonoid.of _ true
  let x₀ : Pointed.JamesConstruction (Pointed.of false) := PresentedMonoid.of _ false
  have hx1 : x₀ = 1 := PresentedMonoid.mk_eq_mk_of_rel ⟨rfl, rfl⟩
  have hc : jamesCount x = Multiplicative.ofAdd 1 :=
    FreeMonoid.lift_eval_of (fun b : Bool => if b then Multiplicative.ofAdd (1 : ℕ) else 1) true
  have hc0 : jamesCount x₀ = 1 :=
    FreeMonoid.lift_eval_of (fun b : Bool => if b then Multiplicative.ofAdd (1 : ℕ) else 1) false
  have hpow : ∀ z, z = x ^ Multiplicative.toAdd (jamesCount z) := fun z =>
    DFunLike.congr_fun (PresentedMonoid.ext _ fun b => by
      cases b
      · change x₀ = x ^ Multiplicative.toAdd (jamesCount x₀)
        rw [hc0, toAdd_one, pow_zero]
        exact hx1
      · change x = x ^ Multiplicative.toAdd (jamesCount x)
        rw [hc, toAdd_ofAdd, pow_one] :
        MonoidHom.id _ = (powersHom _ x).comp jamesCount) z
  let φ : Pointed.JamesConstruction (Pointed.of false) →*
      Pointed.JamesConstruction (Pointed.of false) :=
    PresentedMonoid.lift (fun b : Bool => if b then y else 1) fun a b hab => by
      obtain ⟨rfl, rfl⟩ := hab
      exact (FreeMonoid.lift_eval_of _ _).trans (map_one _).symm
  let g : Pointed.of false ⟶ Pointed.james.obj (Pointed.of false) :=
    ⟨fun b => if b then y else (Pointed.james.obj (Pointed.of false)).point, rfl⟩
  have hk := congrArg
    (fun ψ => Pointed.Hom.toFun ψ (show (Pointed.james.obj (Pointed.of false)).X from y))
    (toMonad_kleisli Pointed.jamesAdj (L := Pointed.of false) g)
  rw [show Pointed.jamesAdj.homEquiv = Pointed.jamesHomEquiv from
    Adjunction.mkOfHomEquiv_homEquiv _] at hk
  change kleisliSq Pointed.james y = φ y at hk
  have hφ : φ x = y := FreeMonoid.lift_eval_of (fun b : Bool => if b then y else 1) true
  obtain ⟨n, hn⟩ : ∃ n, Multiplicative.toAdd (jamesCount y) = n := ⟨_, rfl⟩
  have hy' : y = x ^ n := (hpow y).trans (congrArg (x ^ ·) hn)
  have hxx : x ^ (n * n) = x :=
    calc x ^ (n * n) = (x ^ n) ^ n := pow_mul x n n
      _ = φ (x ^ n) := by rw [map_pow, hφ, ← hy']
      _ = x := (congrArg φ hy'.symm).trans (hk.symm.trans hy)
  have hnn : n * n = 1 := by
    have := congrArg (fun z => Multiplicative.toAdd (jamesCount z)) hxx
    simpa only [map_pow, hc, toAdd_pow, toAdd_ofAdd, smul_eq_mul, mul_one] using this
  have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_right hnn
  exact hne (hy'.trans ((congrArg (x ^ ·) hn1).trans (pow_one x)))

/-- `Ã[K]` and Canon's `ReducedLinearization A K k₀` are the same quotient of
`K →₀ A`. -/
def reducedFreeModuleEquiv (A : Type u) [Ring A] (K : Pointed.{u}) :
    Pointed.ReducedFreeModule A K ≃+ ReducedLinearization A K K.point :=
  QuotientAddGroup.quotientAddEquivOfEq (by
    ext F
    exact ⟨fun ⟨a, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, h⟩⟩)

/-- `Ã[K] ≃+ ReducedLinearization A K k₀`, the identity on classes of finitely supported
functions (Canon's `A[K]`). -/
theorem reducedFreeModule_equiv_linearization (A : Type u) [Ring A] (K : Pointed.{u}) :
    ∃ e : Pointed.ReducedFreeModule A K ≃+ ReducedLinearization A K K.point,
      ∀ F : K →₀ A, e (Submodule.Quotient.mk F) = QuotientAddGroup.mk F :=
  ⟨reducedFreeModuleEquiv A K, fun _ => rfl⟩

/-- `Ã[f]` on classes of finitely supported functions is `mapDomain f`. -/
theorem reducedFreeModule_map_mk (A : Type u) [Ring A] {K L : Pointed.{u}} (f : K ⟶ L)
    (F : K →₀ A) :
    ((Pointed.reducedFreeModule A).map f).toFun (Submodule.Quotient.mk F) =
      (Submodule.Quotient.mk (Finsupp.mapDomain f.toFun F) : Pointed.ReducedFreeModule A L) := by
  change Finsupp.linearCombination A (fun k =>
    (Submodule.Quotient.mk (Finsupp.single (f.toFun k) 1) : Pointed.ReducedFreeModule A L)) F = _
  induction F using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.mapDomain_zero, Submodule.Quotient.mk_zero]
  | add F G hF hG => rw [map_add, hF, hG, Finsupp.mapDomain_add, Submodule.Quotient.mk_add]
  | single a c =>
    rw [Finsupp.linearCombination_single, Finsupp.mapDomain_single, ← Submodule.Quotient.mk_smul,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `Ã[S] = HA`, levelwise: `Ã[Sⁿₖ] ≃ (HA)ₙ,ₖ`, basepoint to basepoint, compatibly with
the simplicial operators and with the `Σₙ`-actions. -/
theorem reducedFreeModule_level_equiv (A : Type u) [Ring A] (n : ℕ) :
    ∃ e : ∀ k, (Pointed.reducedFreeModule A).obj (sphereSpectrum.{u}.levelPt n k) ≃
        ((SSet.SymmetricSpectrum.eilenbergMacLane A).X n).obj k,
      (∀ k, e k ((Pointed.reducedFreeModule A).obj (sphereSpectrum.levelPt n k)).point =
        ((SSet.SymmetricSpectrum.eilenbergMacLane A).base n).app k PUnit.unit) ∧
      (∀ {k k'} (θ : k ⟶ k') x, e k' (((Pointed.reducedFreeModule A).map
          ⟨fun y => (sphereSpectrum.R n).map θ y,
            (NatTrans.naturality_apply (sphereSpectrum.base n) θ PUnit.unit).symm⟩).toFun x) =
        ((SSet.SymmetricSpectrum.eilenbergMacLane A).X n).map θ (e k x)) ∧
      ∀ (γ : Equiv.Perm (Fin n)) k x, e k (((Pointed.reducedFreeModule A).map
          ⟨fun y => (sphereSpectrum.act n γ).hom.app k y,
            ConcreteCategory.congr_hom (NatTrans.congr_app (sphereSpectrum.act_base n γ) k)
              PUnit.unit⟩).toFun x) =
        ((SSet.SymmetricSpectrum.eilenbergMacLane A).act n γ).hom.app k (e k x) := by
  refine ⟨fun k => (reducedFreeModuleEquiv A (sphereSpectrum.levelPt n k)).toEquiv,
    fun k => map_zero (reducedFreeModuleEquiv A (sphereSpectrum.levelPt n k)), fun θ x => ?_,
    fun γ k x => ?_⟩
  all_goals
    obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [reducedFreeModule_map_mk]
    rfl

/-- `Ã` is reduced: it sends a constant map `K → L` to the zero map. -/
theorem reducedFreeModule_reduced (A : Type u) [Ring A] (K L : Pointed.{u})
    (y : (Pointed.reducedFreeModule A).obj K) :
    ((Pointed.reducedFreeModule A).map (⟨fun _ => L.point, rfl⟩ : K ⟶ L)).toFun y =
      ((Pointed.reducedFreeModule A).obj L).point := by
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [reducedFreeModule_map_mk]
  induction F using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapDomain_zero, Submodule.Quotient.mk_zero]; rfl
  | add F G hF hG =>
    rw [Finsupp.mapDomain_add, Submodule.Quotient.mk_add, hF, hG]
    exact add_zero (0 : Pointed.ReducedFreeModule A L)
  | single a c =>
    rw [Finsupp.mapDomain_single]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨c, rfl⟩

/-- For a monad `T` on pointed sets, `μ ∘ T(g ≫ η) = T(g)`. -/
theorem monad_μ_map_comp_η (T : Monad Pointed.{u}) {K L : Pointed.{u}} (g : K ⟶ L)
    (x : T.obj K) :
    (T.μ.app L).toFun ((T.map (g ≫ T.η.app L)).toFun x) = (T.map g).toFun x :=
  congrArg (fun φ : T.obj K ⟶ T.obj L => φ.toFun x)
    (show T.map (g ≫ T.η.app L) ≫ T.μ.app L = T.map g by
      rw [Functor.map_comp, Category.assoc, T.right_unit]
      exact Category.comp_id _)

/-- Schwede's product with a unit `η(b)` is `T(a ↦ μ(a, b))`. -/
theorem tripleMul_η (T : Monad Pointed.{u}) (hT : ∀ (K L : Pointed.{u}) (y : T.obj K),
      (T.map (⟨fun _ => L.point, rfl⟩ : K ⟶ L)).toFun y = (T.obj L).point)
    (R : SSet.SymmetricRingSpectrum.{u}) (n m p : ℕ) (h : n + m = p) (k : SimplexCategoryᵒᵖ)
    (x : T.obj (R.levelPt n k)) (b : (R.R m).obj k) :
    tripleMul T hT R n m p h k x ((T.η.app (R.levelPt m k)).toFun b) =
      (T.map (⟨fun a => (R.μ n m p h).app k ⟨a, b⟩,
        ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_left n m p h) k)
          ⟨PUnit.unit, b⟩⟩ : R.levelPt n k ⟶ R.levelPt p k)).toFun x :=
  (congrArg (fun φ => (T.μ.app _).toFun ((T.map φ).toFun x))
    (Pointed.Hom.ext (funext fun _ =>
      (congrArg (fun φ : R.levelPt m k ⟶ T.obj (R.levelPt p k) => φ.toFun b)
        (T.η.naturality _)).symm))).trans
    (monad_μ_map_comp_η T _ x)

/-- `Ã[S] = HA`, structure maps: under the bijections `e : Ã[Sⁿₖ] ≃ (HA)ₙ,ₖ` of
`reducedFreeModule_level_equiv`, Schwede's product with the unit `η(ι₁ t)` is the structure map
of `HA`: `e(μ(x, η(ι₁ t))) = σₙ(e x, t)`. -/
theorem reducedFreeModule_tripleMul_ι₁ (A : Type u) [Ring A] (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (Pointed.reducedFreeModule A).obj (sphereSpectrum.{u}.levelPt n k))
    (t : (Δ[1] : SSet.{u}).obj k) :
    reducedFreeModuleEquiv A (sphereSpectrum.levelPt (n + 1) k)
        (tripleMul (Pointed.reducedFreeModule A) (reducedFreeModule_reduced A) sphereSpectrum
          n 1 (n + 1) rfl k x (((Pointed.reducedFreeModule A).η.app _).toFun
            (sphereSpectrum.ι₁.app k t))) =
      ((SSet.SymmetricSpectrum.eilenbergMacLane A).σ n).app k
        ⟨reducedFreeModuleEquiv A (sphereSpectrum.levelPt n k) x, t⟩ := by
  rw [tripleMul_η]
  obtain ⟨F, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [reducedFreeModule_map_mk]
  exact congrArg QuotientAddGroup.mk (congrArg (Finsupp.mapDomain · F) (funext fun a =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.SymmetricRingSpectrum.Sanity.sphere_σ_eq_μ.{u} n) k) ⟨a, t⟩))

/-- `Ã[S] = HA`, structure maps, for every evaluation `E` of `Ã` on `S`: under
`e ∘ E.level`, `μₙ,₁(x, ι₁ t)` is `σₙ(e (E.level x), t)` of `HA`. -/
theorem reducedFreeModule_tripleEval_σ (A : Type u) [Ring A]
    (E : TripleEval (Pointed.reducedFreeModule A) sphereSpectrum.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) (x : (E.toRing.R n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    reducedFreeModuleEquiv A (sphereSpectrum.levelPt (n + 1) k)
        (E.level (n + 1) k ((E.toRing.μ n 1 (n + 1) rfl).app k ⟨x, E.toRing.ι₁.app k t⟩)) =
      ((SSet.SymmetricSpectrum.eilenbergMacLane A).σ n).app k
        ⟨reducedFreeModuleEquiv A (sphereSpectrum.levelPt n k) (E.level n k x), t⟩ := by
  rw [E.level_μ, E.level_ι₁]
  exact reducedFreeModule_tripleMul_ι₁ A n k (E.level n k x) t

/-- For `S : SM`, `m ↦ [m, ι₀]` is multiplicative into the zeroth monoid `(SM)₀` (false for the
opposite multiplication when `M` is not commutative). -/
theorem sphericalMonoidRing_zeroth_mul (M : Type u) [Monoid M] (S : SphericalMonoidRing M)
    (k : SimplexCategoryᵒᵖ) (m m' : M) :
    letI := S.toRing.zerothMonoid k
    let f : M → (S.toRing.R 0).obj k := fun m => (S.level 0 k).symm
      (Quot.mk _ (m, sphereSpectrum.ι₀.app k PUnit.unit))
    f (m * m') = f m * f m' := by
  have hι : (sphereSpectrum.μ 0 0 0 rfl).app k
      ⟨sphereSpectrum.ι₀.app k PUnit.unit, sphereSpectrum.ι₀.app k PUnit.unit⟩ =
        sphereSpectrum.ι₀.app k PUnit.unit :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (sphereSpectrum.μ_unit_left 0) k)
      ⟨PUnit.unit, sphereSpectrum.ι₀.app k PUnit.unit⟩
  refine (S.level 0 k).injective (((S.level 0 k).apply_symm_apply _).trans ?_)
  refine Eq.symm ((S.level_μ _ _ _ _ _ _ _).trans ((congrArg₂ (tripleMul _ S.reduced _ 0 0 0 rfl k)
    ((S.level 0 k).apply_symm_apply _) ((S.level 0 k).apply_symm_apply _)).trans ?_))
  exact congrArg (Quot.mk _) (Prod.ext (by simp only [mul_one]) hι)

/-- Schwede Example 3.43 for inhabitants `E : RM`:
`μ((m, a), (m', b)) = (m m', μ(a, b))` through the level bijections. -/
theorem monoidRing_level_μ (M : Type u) [Monoid M] (R : SSet.SymmetricRingSpectrum.{u})
    (E : MonoidRing M R) (n m p : ℕ) (h : n + m = p) (k : SimplexCategoryᵒᵖ) (m₁ m₂ : M)
    (a : (R.R n).obj k) (b : (R.R m).obj k) :
    E.level p k ((E.toRing.μ n m p h).app k
        ⟨(E.level n k).symm (Quot.mk _ (m₁, a)), (E.level m k).symm (Quot.mk _ (m₂, b))⟩) =
      (Quot.mk _ (m₁ * m₂, (R.μ n m p h).app k ⟨a, b⟩) : Pointed.SmashPlus M (R.levelPt p k)) := by
  refine (E.level_μ _ _ _ _ _ _ _).trans ((congrArg₂ (tripleMul _ E.reduced R n m p h k)
    ((E.level n k).apply_symm_apply _) ((E.level m k).apply_symm_apply _)).trans ?_)
  exact congrArg (Quot.mk _) (Prod.ext (by simp only [mul_one]) rfl)

/-- `I(B̃(f))` on representatives: `p ↦ p[k := f k]`. -/
theorem augmentationIdealTriple_map_val (B : Type u) [CommRing B] {K L : Pointed.{u}}
    (f : K ⟶ L)
    (z : (Pointed.augmentationIdealTriple B).obj K) :
    (((Pointed.augmentationIdealTriple B).map f).toFun z).1 =
      Pointed.reducedPolynomialLift B K
        (fun k => Ideal.Quotient.mk _ (MvPolynomial.X (f.toFun k)))
        ((congrArg (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) f.map_point).trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))) z.1 :=
  rfl

/-- Kleisli extension `μ ∘ I(B̃(f))` of the augmentation-ideal triple is substitution
`p ↦ p[k := f k]`. -/
theorem augmentationIdealTriple_kleisli_val (B : Type u) [CommRing B] {K L : Pointed.{u}}
    (f : K ⟶ (Pointed.augmentationIdealTriple B).obj L)
    (z : (Pointed.augmentationIdealTriple B).obj K) :
    (((Pointed.augmentationIdealTriple B).μ.app L).toFun
        (((Pointed.augmentationIdealTriple B).map f).toFun z)).1 =
      Pointed.reducedPolynomialLift B K
        (fun k => Subtype.val (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom))
          (f.toFun k)) (congrArg Subtype.val f.map_point) z.1 :=
  AlgHom.congr_fun (Ideal.Quotient.algHom_ext B (MvPolynomial.algHom_ext fun k =>
    (congrArg (Pointed.reducedPolynomialLift B ((Pointed.augmentationIdealTriple B).obj L)
      (fun z => Subtype.val (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom)) z) rfl)
      (MvPolynomial.aeval_X (fun k => Ideal.Quotient.mk _ (MvPolynomial.X (f.toFun k))) k)).trans
    ((MvPolynomial.aeval_X
      (fun z => Subtype.val (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom)) z)
      (f.toFun k)).trans
    (MvPolynomial.aeval_X (fun k => Subtype.val
      (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom)) (f.toFun k)) k).symm)) :
    (Pointed.reducedPolynomialLift B ((Pointed.augmentationIdealTriple B).obj L)
      (fun z => Subtype.val (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom)) z)
      rfl).comp (Pointed.reducedPolynomialLift B K
        (fun k => Ideal.Quotient.mk _ (MvPolynomial.X (f.toFun k)))
        ((congrArg (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) f.map_point).trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)))) =
      Pointed.reducedPolynomialLift B K
        (fun k => Subtype.val (p := (· ∈ RingHom.ker (Pointed.reducedPolynomialAug B L).hom))
          (f.toFun k)) (congrArg Subtype.val f.map_point)) z.1

/-- `reducedPolynomialLift` on the class of a polynomial, for `K = Pointed.of x₀`. -/
theorem reducedPolynomialLift_mk_of (B : Type u) [CommRing B] {X : Type u} (x₀ : X)
    {C : Type u} [CommRing C] [Algebra B C] (f : X → C) (hf : f x₀ = 0) (p : MvPolynomial X B) :
    Pointed.reducedPolynomialLift B (Pointed.of x₀) f hf
      (Ideal.Quotient.mk (Ideal.span {MvPolynomial.X x₀}) p) = MvPolynomial.aeval f p :=
  rfl

/-- `DB ≠ HB`: the level-0 multiplication of every `D : DB` (`B = ℤ`) is not commutative; Schwede's
product on `I(ℤ̃(S⁰))`, as we read it, is substitution, `X² ∘ 2X = 4X² ≠ 2X² = 2X ∘ X²` (this differs for `HB`, where
it is multiplication in `ℤ`). -/
theorem augmentationIdealSpectrum_zeroth_not_comm (D : AugmentationIdealSpectrum.{0} ℤ) :
    ∃ k x y, (D.toRing.μ 0 0 0 rfl).app k ⟨x, y⟩ ≠ (D.toRing.μ 0 0 0 rfl).app k ⟨y, x⟩ := by
  classical
  let k : SimplexCategoryᵒᵖ := Opposite.op (SimplexCategory.mk 0)
  let K := sphereSpectrum.{0}.levelPt 0 k
  let v : K := sphereSpectrum.{0}.ι₀.app k PUnit.unit
  have hv : (sphereSpectrum.{0}.μ 0 0 0 rfl).app k ⟨v, v⟩ = v :=
    congrArg Option.some (Subtype.ext (funext fun i => i.elim0))
  have hvp : v ≠ K.point := Option.some_ne_none _
  obtain ⟨a, ha⟩ : ∃ a : (Pointed.augmentationIdealTriple ℤ).obj K,
      a.1 = Ideal.Quotient.mk _ (MvPolynomial.X v ^ 2) :=
    ⟨⟨_, RingHom.mem_ker.2 (show MvPolynomial.aeval (fun _ => (0 : ℤ)) (MvPolynomial.X v ^ 2) = 0
      by simp only [MvPolynomial.aeval_zero', Algebra.algebraMap_self, map_pow,
        MvPolynomial.constantCoeff_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        eq_intCast, Int.cast_zero])⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Pointed.augmentationIdealTriple ℤ).obj K,
      b.1 = Ideal.Quotient.mk _ (2 * MvPolynomial.X v) :=
    ⟨⟨_, RingHom.mem_ker.2 (show MvPolynomial.aeval (fun _ => (0 : ℤ)) (2 * MvPolynomial.X v) = 0
      by simp only [MvPolynomial.aeval_zero', Algebra.algebraMap_self, map_mul,
        MvPolynomial.constantCoeff_X, mul_zero, eq_intCast, Int.cast_zero])⟩, rfl⟩
  refine ⟨k, (D.level 0 k).symm a, (D.level 0 k).symm b, fun h => ?_⟩
  have h' := congrArg (fun z => Pointed.reducedPolynomialLift ℤ K
    (fun w => if w = v then (1 : ℤ) else 0) (if_neg hvp.symm) (D.level 0 k z).1) h
  dsimp only [K, v] at ha hb hv hvp h'
  simp only [D.level_μ, Equiv.apply_symm_apply, tripleMul, augmentationIdealTriple_kleisli_val,
    augmentationIdealTriple_map_val, ha, hb, reducedPolynomialLift_mk_of, map_pow, map_mul,
    MvPolynomial.aeval_X, map_ofNat, hv, if_pos] at h'
  exact absurd h' (by decide)

namespace MonoidRingPrep

section

variable (M : Type u) [Monoid M] (R : SSet.SymmetricRingSpectrum.{u})

/-- `M₊ ∧ −` on a pointed map, on representatives: `[m, x] ↦ [m, f x]`. -/
theorem smash_map_mk {K L : Pointed.{u}} (f : K ⟶ L) (m : M) (x : K) :
    ((Pointed.monoidSmash M).map f).toFun (Quot.mk _ (m, x) : Pointed.SmashPlus M K) =
      (Quot.mk _ (m, f.toFun x) : Pointed.SmashPlus M L) :=
  congrArg (Quot.mk _) (Prod.ext (mul_one m) rfl)

/-- The pointed map `(Rₙ)ₖ → (Rₙ)ₖ'` of a simplicial operator. -/
def levelHom (n : ℕ) {k k' : SimplexCategoryᵒᵖ} (θ : k ⟶ k') :
    R.levelPt n k ⟶ R.levelPt n k' :=
  ⟨fun y => (R.R n).map θ y, (NatTrans.naturality_apply (R.base n) θ PUnit.unit).symm⟩

/-- The pointed map `(Rₙ)ₖ → (Rₙ)ₖ` of a based self-map of `Rₙ`. -/
def levelEnd (n : ℕ) (f : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n)
    (k : SimplexCategoryᵒᵖ) : R.levelPt n k ⟶ R.levelPt n k :=
  ⟨fun y => f.app k y, ConcreteCategory.congr_hom (NatTrans.congr_app hf k) PUnit.unit⟩

/-- The simplicial set `M₊ ∧ Rₙ`, `k ↦ M₊ ∧ (Rₙ)ₖ`. -/
def level (n : ℕ) : SSet.{u} where
  obj k := (Pointed.monoidSmash M).obj (R.levelPt n k)
  map θ := TypeCat.ofHom ((Pointed.monoidSmash M).map (levelHom R n θ)).toFun
  map_id k := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (mul_one m) ?_)
    simp [levelHom]
  map_comp θ θ' := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    simp [levelHom]

/-- `M₊ ∧ f` for a based self-map `f` of `Rₙ`. -/
def levelMap (n : ℕ) (f : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n) :
    level M R n ⟶ level M R n where
  app k := TypeCat.ofHom ((Pointed.monoidSmash M).map (levelEnd R n f hf k)).toFun
  naturality k k' θ := by
    ext x
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    exact NatTrans.naturality_apply f θ y

/-- `M₊ ∧ −` preserves inverse pairs of based maps of `Rₙ`. -/
theorem levelMap_inv (n : ℕ) (f g : R.R n ⟶ R.R n) (hf : R.base n ≫ f = R.base n)
    (hg : R.base n ≫ g = R.base n) (hfg : f ≫ g = 𝟙 _) :
    levelMap M R n f hf ≫ levelMap M R n g hg = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
  induction x using Quot.ind with | mk p => ?_
  obtain ⟨m, y⟩ := p
  exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
    (NatTrans.congr_app hfg k) y))

/-- The inverse of `γ` acting on `Rₙ` fixes the basepoint. -/
theorem base_comp_inv (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    R.base n ≫ (R.act n γ : R.R n ≅ R.R n).inv = R.base n := by
  conv_lhs => rw [← R.act_base n γ]
  rw [Category.assoc, Iso.hom_inv_id (R.act n γ : R.R n ≅ R.R n), Category.comp_id]

/-- `Σₙ` acting on `M₊ ∧ Rₙ` through its action on `Rₙ`. -/
def act (n : ℕ) : Equiv.Perm (Fin n) →* Aut (level M R n) where
  toFun γ :=
    { hom := levelMap M R n (R.act n γ : R.R n ≅ R.R n).hom (R.act_base n γ)
      inv := levelMap M R n (R.act n γ : R.R n ≅ R.R n).inv (base_comp_inv R n γ)
      hom_inv_id := levelMap_inv M R n _ _ _ _ (R.act n γ : R.R n ≅ R.R n).hom_inv_id
      inv_hom_id := levelMap_inv M R n _ _ _ _ (R.act n γ : R.R n ≅ R.R n).inv_hom_id }
  map_one' := by
    refine Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (congrArg
      (fun e : Aut (R.R n) => (Iso.hom e).app k y) (map_one (R.act n))))
  map_mul' γ τ := by
    refine Iso.ext (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_))
    induction x using Quot.ind with | mk p => ?_
    obtain ⟨m, y⟩ := p
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (congrArg
      (fun e : Aut (R.R n) => (Iso.hom e).app k y) (map_mul (R.act n) γ τ)))

/-- The basepoint `[1, ∗]` of `M₊ ∧ Rₙ`. -/
def base (n : ℕ) : 𝟙_ SSet.{u} ⟶ level M R n where
  app k := TypeCat.ofHom fun _ => ((Pointed.monoidSmash M).obj (R.levelPt n k)).point
  naturality k k' θ := by
    ext
    exact ((Pointed.monoidSmash M).map (levelHom R n θ)).map_point.symm

/-- The multiplication `[m, x] ∧ [m', y] ↦ [m m', μ(x, y)]`, Schwede's `tripleMul`. -/
def mul (n m p : ℕ) (h : n + m = p) : level M R n ⊗ level M R m ⟶ level M R p where
  app k := TypeCat.ofHom fun xy =>
    tripleMul (Pointed.monoidSmash M) (TripleSanity.monoidSmash_reduced M) R n m p h k xy.1 xy.2
  naturality k k' θ := by
    ext ⟨x, y⟩
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    refine congrArg (Quot.mk _) (Prod.ext (by simp) ?_)
    exact NatTrans.naturality_apply (R.μ n m p h) θ ⟨a, b⟩

/-- The unit `ι₀` followed by `η = [1, −]`. -/
def unit₀ : 𝟙_ SSet.{u} ⟶ level M R 0 where
  app k := TypeCat.ofHom fun u => ((Pointed.monoidSmash M).η.app (R.levelPt 0 k)).toFun
    (R.ι₀.app k u)
  naturality k k' θ := by
    ext u
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (NatTrans.naturality_apply R.ι₀ θ u))

/-- The unit `ι₁` followed by `η = [1, −]`. -/
def unit₁ : Δ[1] ⟶ level M R 1 where
  app k := TypeCat.ofHom fun t => ((Pointed.monoidSmash M).η.app (R.levelPt 1 k)).toFun
    (R.ι₁.app k t)
  naturality k k' θ := by
    ext t
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (NatTrans.naturality_apply R.ι₁ θ t))

/-- The monoid ring spectrum `M₊ ∧ R` (Schwede, Example 3.43) as a simplicial symmetric
ring spectrum: levels `M₊ ∧ Rₙ`, `μ([m, x], [m', y]) = [m m', μ(x, y)]`, units `[1, ι₀]`,
`[1, ι₁]`. -/
def monoidRingSpectrum : SSet.SymmetricRingSpectrum.{u} where
  R := level M R
  base := base M R
  act := act M R
  act_base n γ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact ((Pointed.monoidSmash M).map _).map_point
  μ := mul M R
  μ_base_left n m p h := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, y⟩ => ?_)
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₂, b⟩ := b
    exact Quot.sound ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_left n m p h) k)
      ⟨u, b⟩, rfl⟩
  μ_base_right n m p h := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact Quot.sound ⟨ConcreteCategory.congr_hom (NatTrans.congr_app (R.μ_base_right n m p h) k)
      ⟨a, u⟩, rfl⟩
  μ_equivariant n m p h γ τ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_equivariant n m p h γ τ) k) ⟨a, b⟩))
  ι₀ := unit₀ M R
  ι₁ := unit₁ M R
  ι₁_boundary := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact congrArg (Quot.mk _) (Prod.ext rfl (ConcreteCategory.congr_hom
      (NatTrans.congr_app R.ι₁_boundary k) t))
  μ_assoc n m p := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, z⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    induction y using Quot.ind with | mk b => ?_
    induction z using Quot.ind with | mk c => ?_
    obtain ⟨m₁, a⟩ := a
    obtain ⟨m₂, b⟩ := b
    obtain ⟨m₃, c⟩ := c
    exact congrArg (Quot.mk _) (Prod.ext (by simp [mul_assoc]) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_assoc n m p) k) ⟨⟨a, b⟩, c⟩))
  μ_unit_left n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨u, x⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_unit_left n) k) ⟨u, a⟩))
  μ_unit_right n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, u⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_unit_right n) k) ⟨a, u⟩))
  μ_central n := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, t⟩ => ?_)
    induction x using Quot.ind with | mk a => ?_
    obtain ⟨m₁, a⟩ := a
    exact congrArg (Quot.mk _) (Prod.ext (by simp) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.μ_central n) k) ⟨a, t⟩))

/-- The monoid ring spectrum `RM = M₊ ∧ R` as Schwede's triple `K ↦ M₊ ∧ K` evaluated on
`R` (Example 3.43): the levelwise bijections are identities. -/
def monoidRing : TripleEval (Pointed.monoidSmash M) R where
  reduced := TripleSanity.monoidSmash_reduced M
  toRing := monoidRingSpectrum M R
  level _ _ := Equiv.refl _
  level_map _ _ _ _ _ := rfl
  level_base _ _ := rfl
  level_act _ _ _ _ := rfl
  level_μ _ _ _ _ _ _ _ := rfl
  level_ι₀ _ := rfl
  level_ι₁ _ _ := rfl

end

end MonoidRingPrep

/-- The spherical group ring `S[C₂]` of the cyclic group of order two (Schwede §7.3, third
bullet: the triple `K ↦ M₊ ∧ K` evaluated on the sphere spectrum, `(S[C₂])ₙ = C₂₊ ∧ Sⁿ`), with
`μ([g, x], [g', y]) = [g g', μ(x, y)]`.
Catalogue: ht-con-spherical-monoid-ring. -/
def sphericalGroupRingC2_prepWitness :
    TripleEval (Pointed.monoidSmash (Multiplicative (ZMod 2))) sphereSpectrum.{0} :=
  MonoidRingPrep.monoidRing (Multiplicative (ZMod 2)) sphereSpectrum.{0}

open Classical in
/-- `S[C₂]` is not the sphere spectrum: in `(S[C₂])₀ = C₂₊ ∧ S⁰` the two lifts `[g, ι₀]`,
`[1, ι₀]` of the unit `ι₀` are distinct (`g` the generator of `C₂`). -/
theorem sphericalGroupRingC2_prepWitness_level_zero_ne (k : SimplexCategoryᵒᵖ) :
    (Quot.mk _ (Multiplicative.ofAdd (1 : ZMod 2), sphereSpectrum.ι₀.app k PUnit.unit) :
      Pointed.SmashPlus _ (sphereSpectrum.{0}.levelPt 0 k)) ≠
      Quot.mk _ (1, sphereSpectrum.ι₀.app k PUnit.unit) := by
  intro h
  have hι : sphereSpectrum.{0}.ι₀.app k PUnit.unit ≠ (sphereSpectrum.{0}.levelPt 0 k).point :=
    Option.some_ne_none _
  have := congrArg (Quot.lift (fun p : Multiplicative (ZMod 2) × sphereSpectrum.{0}.levelPt 0 k =>
    if p.2 = (sphereSpectrum.{0}.levelPt 0 k).point then 1 else p.1)
    fun a b hab => by simp only [hab.1, hab.2, if_true]) h
  simp only [hι, if_false] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- Agreement: Mathlib's `Monad` is a triple in the source's sense — a functor `T` with natural
transformations `η : 1 → T`, `μ : T T → T` such that `μ ∘ T μ = μ ∘ μ T` and
`μ ∘ η T = 1 = μ ∘ T η` (a triple on `Set_*` is a `Monad Pointed`).
Catalogue: ht-def-monad-3. -/
theorem monad_agreement {C : Type*} [Category C] (T : C ⥤ C) (η : 𝟭 C ⟶ T)
    (μ : T ⋙ T ⟶ T) :
    (∃ M : Monad C, M.toFunctor = T ∧ HEq M.η η ∧ HEq M.μ μ) ↔
      ((∀ X, T.map (μ.app X) ≫ μ.app _ = μ.app _ ≫ μ.app _) ∧
        (∀ X, η.app (T.obj X) ≫ μ.app _ = 𝟙 _) ∧
        ∀ X, T.map (η.app X) ≫ μ.app _ = 𝟙 _) := by
  constructor
  · rintro ⟨⟨T', η', μ', ha, hl, hr⟩, rfl, h1, h2⟩
    obtain rfl := eq_of_heq h1
    obtain rfl := eq_of_heq h2
    exact ⟨ha, hl, hr⟩
  · rintro ⟨ha, hl, hr⟩
    exact ⟨⟨T, η, μ, ha, hl, hr⟩, rfl, HEq.rfl, HEq.rfl⟩

/-- Agreement: an algebra of Mathlib's `Monad.Algebra T` on an object `A` is exactly the source's
`T`-algebra structure, a map `α : T A → A` with `α ∘ η_A = 1` and `α ∘ T α = α ∘ m_A`.
Catalogue: ht-def-algebra-over-a-monad-2. -/
theorem monadAlgebra_agreement {C : Type*} [Category C] (T : Monad C) (A : C)
    (a : T.obj A ⟶ A) :
    (∃ alg : Monad.Algebra T, alg.A = A ∧ HEq alg.a a) ↔
      (T.η.app A ≫ a = 𝟙 A ∧ T.map a ≫ a = T.μ.app A ≫ a) := by
  constructor
  · rintro ⟨⟨A', a', hu, ha⟩, rfl, h⟩
    obtain rfl := eq_of_heq h
    exact ⟨hu, ha.symm⟩
  · rintro ⟨hu, ha⟩
    exact ⟨⟨A, a, hu, ha.symm⟩, rfl, HEq.rfl⟩

/-- Agreement, free algebras: Mathlib's free `T`-algebra `f^T K` on `K` is `T K` with structure
map `m_K`, and `f^T` is left adjoint to the forgetful functor `f_T`, with `f_T ∘ f^T = T`.
Catalogue: ht-def-algebra-over-a-monad-2. -/
theorem monadAlgebra_free_agreement {C : Type*} [Category C] (T : Monad C) (K : C) :
    ((Monad.free T).obj K).A = T.obj K ∧ HEq ((Monad.free T).obj K).a (T.μ.app K) ∧
      Nonempty (Monad.free T ⊣ Monad.forget T) ∧
      Monad.free T ⋙ Monad.forget T = T.toFunctor :=
  ⟨rfl, HEq.rfl, ⟨T.adj⟩, rfl⟩

end TripleSanity
