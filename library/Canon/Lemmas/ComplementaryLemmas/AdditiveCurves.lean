import Canon.RingTheory.FormalGroup.Cartier.Ring

/-!
# The curves of the additive formal group as a module over the Cartier ring

The curves of the additive formal group law over a ring `A` are the power series in one variable
without constant term. They form an abelian group on which the ring `Cart(A)` of the natural
operators on curves acts by additive maps.
-/

noncomputable section

universe u

namespace GaCartierModel

open MvPowerSeries InfiniteDimFormalGroup CategoryTheory Filter Topology

section Plumbing

variable (A : Type u) [CommRing A]

/-- `(Xᵢ + Xⱼ)(a) = aᵢ + aⱼ`. -/
theorem subst_X_add_X {σ τ : Type*} {a : σ → MvPowerSeries τ A} (ha : HasSubst a) (i j : σ) :
    (X i + X j : MvPowerSeries σ A).subst a = a i + a j := by
  rw [← coe_substAlgHom ha, map_add, coe_substAlgHom, subst_X ha, subst_X ha]

variable {A}

open Classical in
/-- The linear series `Σ cᵢ Xᵢ` in the variables `Xᵢ`, `i ∈ ℕ`. -/
def linSeries (c : ℕ → A) : MvPowerSeries ℕ A := fun d ↦
  if h : ∃ i, d = Finsupp.single i 1 then c h.choose else 0

/-- The coefficient of `Xᵢ` in `Σ cⱼ Xⱼ` is `cᵢ`. -/
theorem coeff_linSeries_single (c : ℕ → A) (i : ℕ) :
    coeff (Finsupp.single i 1) (linSeries c) = c i := by
  have h : ∃ j, Finsupp.single i 1 = Finsupp.single j 1 := ⟨i, rfl⟩
  change linSeries c (Finsupp.single i 1) = c i
  simp only [linSeries]
  rw [dif_pos h, ← Finsupp.single_left_injective one_ne_zero (Exists.choose_spec h)]

/-- The non-linear coefficients of `Σ cⱼ Xⱼ` vanish. -/
theorem coeff_linSeries_of_not (c : ℕ → A) (d : ℕ →₀ ℕ) (h : ¬ ∃ i, d = Finsupp.single i 1) :
    coeff d (linSeries c) = 0 := by
  change linSeries c d = 0
  simp only [linSeries]
  rw [dif_neg h]

/-- `(Σ cᵢ Xᵢ)(η) = Σ cᵢ ηᵢ`, coefficientwise. -/
theorem coeff_subst_linSeries {τ : Type*} (c : ℕ → A) {η : ℕ → MvPowerSeries τ A}
    (hη : HasSubst η) (e : τ →₀ ℕ) :
    coeff e ((linSeries c).subst η) = ∑ᶠ i, c i * coeff e (η i) := by
  rw [coeff_subst hη, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ _
    (Set.range fun i ↦ Finsupp.single i 1) ?_,
    finsum_mem_range (Finsupp.single_left_injective one_ne_zero)]
  · refine finsum_congr fun i ↦ ?_
    rw [coeff_linSeries_single, Finsupp.prod_single_index (h := fun s e ↦ η s ^ e) (pow_zero _),
      pow_one, smul_eq_mul]
  · intro d hd
    simp only [Set.mem_univ, Set.mem_range, true_iff]
    by_contra h
    apply hd
    rw [coeff_linSeries_of_not c d (fun ⟨i, hi⟩ ↦ h ⟨i, hi.symm⟩), zero_smul]

/-- Finitely many `cᵢ · coeff_e ηᵢ` are nonzero. -/
theorem finite_support_mul {τ : Type*} {η : ℕ → MvPowerSeries τ A} (hη : HasSubst η)
    (c : ℕ → A) (e : τ →₀ ℕ) : (Function.support fun i ↦ c i * coeff e (η i)).Finite :=
  (hη.coeff_zero e).subset fun i hi h ↦ hi (by simp [h])

/-- `Σ cᵢ Xᵢ` has no constant term. -/
theorem constantCoeff_linSeries (c : ℕ → A) : constantCoeff (linSeries c) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_linSeries_of_not]
  rintro ⟨i, hi⟩
  have := congrArg (fun d : ℕ →₀ ℕ ↦ d i) hi
  simp at this

end Plumbing

section Additive

variable (A : Type u) [CommRing A]

/-- `(X + Y)(f, g) = f + g` for the additive law. -/
theorem subst₂_additive {I τ : Type*} (f g : I → MvPowerSeries τ A) :
    subst₂ (fun i ↦ (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A)) f g = f + g := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × I) A) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × I) A) :
        MvPowerSeries (Fin 2 × I) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  simp only [subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- The additive formal group law `𝔾̂_a^I`, `F(X, Y) = X + Y`. -/
def addLaw (I : Type*) : InfiniteDimFormalGroup A I where
  law i := X (0, i) + X (1, i)
  modEqDegree_law _ _ _ := rfl
  hasSubst_law := by
    classical
    refine ⟨fun s ↦ ?_, fun d ↦ (d.support.finite_toSet.image Prod.snd).subset fun i hi ↦ ?_⟩
    · rw [map_add, constantCoeff_X, constantCoeff_X, add_zero]
      exact IsNilpotent.zero
    · by_contra hn
      apply hi
      rw [map_add, coeff_X, coeff_X, if_neg, if_neg, add_zero]
      · exact fun hd ↦ hn ⟨(1, i), by simp [hd], rfl⟩
      · exact fun hd ↦ hn ⟨(0, i), by simp [hd], rfl⟩
  assoc := by simp only [subst₂_additive, add_assoc]

/-- The additive law is commutative. -/
instance (I : Type*) : (addLaw A I).IsComm :=
  ⟨by simp only [addLaw, subst₂_additive]; funext i; exact add_comm _ _⟩

/-- `𝔾̂_a` as an object of `FGA`. -/
def ga : FGA.{u, 0} A := ⟨Unit, addLaw A Unit⟩

/-- `𝔾̂_a²` as an object of `FGA`. -/
def ga2 : FGA.{u, 0} A := ⟨Fin 2, addLaw A (Fin 2)⟩

/-- The curves `𝒞(𝔾̂_a; A)`: series `γ(t)` with `γ(0) = 0`, under `γ +_F δ = γ + δ`. -/
def GaCurve : Type u := Mor A Unit Unit

variable {A}

/-- The sum of morphisms into `𝔾̂_a^J` is the sum of components. -/
theorem add_toFun {I J : Type*} (α β : Mor A I J) (j : J) :
    Mor.toFun (Mor.add (addLaw A J) α β) j = Mor.toFun α j + Mor.toFun β j :=
  subst_X_add_X A (α.pair β).hasSubst (0, j) (1, j)

/-- A curve from a series with zero constant term. -/
def mkCurve (f : Unit → MvPowerSeries Unit A) (hf : ∀ j, constantCoeff (f j) = 0) : GaCurve A :=
  (⟨f, hf, hasSubst_of_constantCoeff_zero hf⟩ : Mor A Unit Unit)

instance : Add (GaCurve A) := ⟨Mor.add (addLaw A Unit)⟩
instance : Zero (GaCurve A) := ⟨(0 : Mor A Unit Unit)⟩
instance : Neg (GaCurve A) :=
  ⟨fun x ↦ mkCurve (-Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩
instance : Sub (GaCurve A) :=
  ⟨fun x y ↦ mkCurve (Mor.toFun x - Mor.toFun y) fun j ↦ by
    simp [Mor.constantCoeff_eq_zero x j, Mor.constantCoeff_eq_zero y j]⟩
instance : SMul ℕ (GaCurve A) :=
  ⟨fun n x ↦ mkCurve (n • Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩
instance : SMul ℤ (GaCurve A) :=
  ⟨fun n x ↦ mkCurve (n • Mor.toFun x) fun j ↦ by simp [Mor.constantCoeff_eq_zero x j]⟩

/-- `𝒞(𝔾̂_a; A)` is an abelian group under `+_F` (the sum of series). -/
instance : AddCommGroup (GaCurve A) :=
  Function.Injective.addCommGroup (fun x : GaCurve A ↦ Mor.toFun x)
    (fun _ _ h ↦ Mor.ext h) rfl (fun x y ↦ funext (add_toFun x y)) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The sum of curves of `𝔾̂_a` is the sum of series. -/
theorem gaCurve_add_toFun (x y : GaCurve A) (j : Unit) :
    Mor.toFun (x + y : GaCurve A) j = Mor.toFun x j + Mor.toFun y j :=
  add_toFun x y j

/-- The projection `𝔾̂_a² → 𝔾̂_a`, `X ↦ X_k`. -/
def projHom (k : Fin 2) : Hom (addLaw A (Fin 2)) (addLaw A Unit) where
  toFun _ := X k
  constantCoeff_eq_zero _ := constantCoeff_X _
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  map_add := Mor.ext (funext fun _ ↦ by
    change (X k).subst (addLaw A (Fin 2)).law = Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (X k).subst (addLaw A (Fin 2)).law =
      (X k).subst (Mor.var 0 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun +
        (X k).subst (Mor.var 1 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun
    rw [subst_X (addLaw A (Fin 2)).hasSubst_law, subst_X (Mor.var 0).hasSubst,
      subst_X (Mor.var 1).hasSubst]
    rfl)

/-- The sum `𝔾̂_a² → 𝔾̂_a`, `X ↦ X_0 + X_1`. -/
def sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit) where
  toFun _ := X 0 + X 1
  constantCoeff_eq_zero _ := by simp
  hasSubst := hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  map_add := Mor.ext (funext fun _ ↦ by
    change (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst (addLaw A (Fin 2)).law =
      Mor.toFun (Mor.add (addLaw A Unit) _ _) ()
    rw [add_toFun]
    change (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst (addLaw A (Fin 2)).law =
      (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst
          (Mor.var 0 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun +
        (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst
          (Mor.var 1 : Mor A (Fin 2 × Fin 2) (Fin 2)).toFun
    rw [subst_X_add_X A (addLaw A (Fin 2)).hasSubst_law, subst_X_add_X A (Mor.var 0).hasSubst,
      subst_X_add_X A (Mor.var 1).hasSubst]
    change (X (0, 0) + X (1, 0)) + (X (0, 1) + X (1, 1)) =
      (X (0, 0) + X (0, 1)) + (X (1, 0) + X (1, 1) : MvPowerSeries (Fin 2 × Fin 2) A)
    abel)

/-- Naturality of an operator along a homomorphism, evaluated at a curve. -/
theorem app_comp (Q : FGA.CartierRing.{u, 0} A) {F G : FGA.{u, 0} A} (α : F ⟶ G)
    (γ : F.law.Curve) : NatTrans.app Q G (Mor.comp (Hom.toMor (α : Hom F.law G.law)) γ) =
      Mor.comp (Hom.toMor (α : Hom F.law G.law)) (NatTrans.app Q F γ) := by
  let a : Mor A F.ι G.ι := Hom.toMor (α : Hom F.law G.law)
  have h := ConcreteCategory.congr_hom (Q.naturality α) γ
  change NatTrans.app Q G (a.comp γ) = a.comp (NatTrans.app Q F γ) at h
  exact h

/-- The curve `(x(t), y(t))` of `𝔾̂_a²`. -/
def pairCurve (x y : GaCurve A) : Mor A Unit (Fin 2) :=
  ⟨fun k ↦ ![Mor.toFun x (), Mor.toFun y ()] k, fun k ↦ by
      fin_cases k
      · exact Mor.constantCoeff_eq_zero x ()
      · exact Mor.constantCoeff_eq_zero y (),
    hasSubst_of_constantCoeff_zero fun k ↦ by
      fin_cases k
      · exact Mor.constantCoeff_eq_zero x ()
      · exact Mor.constantCoeff_eq_zero y ()⟩

/-- The evaluation `Q ↦ Q_{𝔾̂_a}(γ)` of an operator on `𝒞(𝔾̂_a; A)`. -/
def ev (Q : FGA.CartierRing.{u, 0} A) (x : GaCurve A) : GaCurve A := NatTrans.app Q (ga A) x

/-- `(X₀ + X₁)(η) = η₀ + η₁` for a curve `η` of `𝔾̂_a²`. -/
theorem sum_comp (η : Mor A Unit (Fin 2)) :
    (Mor.comp (Hom.toMor sumHom) η : Mor A Unit Unit) =
      @HAdd.hAdd (GaCurve A) (GaCurve A) (GaCurve A) _ (Mor.comp (Hom.toMor (projHom 0)) η)
        (Mor.comp (Hom.toMor (projHom 1)) η) :=
  Mor.ext (funext fun _ ↦ (show (X 0 + X 1 : MvPowerSeries (Fin 2) A).subst η.toFun =
      (X 0 : MvPowerSeries (Fin 2) A).subst η.toFun + (X 1 : MvPowerSeries (Fin 2) A).subst η.toFun
    by rw [subst_X_add_X A η.hasSubst, subst_X η.hasSubst, subst_X η.hasSubst]).trans
    (gaCurve_add_toFun (Mor.comp (Hom.toMor (projHom 0)) η)
      (Mor.comp (Hom.toMor (projHom 1)) η) ()).symm)

/-- Every operator of `Cart(A)` is additive on `𝒞(𝔾̂_a; A)`: naturality along the sum and the
projections `𝔾̂_a² → 𝔾̂_a`. -/
theorem ev_add (Q : FGA.CartierRing.{u, 0} A) (x y : GaCurve A) :
    ev Q (x + y) = ev Q x + ev Q y := by
  have hs : x + y = Mor.comp (Hom.toMor (sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (pairCurve x y) :=
    Mor.ext (funext fun _ ↦ (gaCurve_add_toFun x y ()).trans
      (subst_X_add_X A (Mor.hasSubst (pairCurve x y)) 0 1).symm)
  have hp (k : Fin 2) : (Mor.comp (Hom.toMor (projHom k : Hom (addLaw A (Fin 2))
      (addLaw A Unit))) (pairCurve x y) : Mor A Unit Unit) = ![x, y] k :=
    Mor.ext (funext fun _ ↦ by
      rw [show Mor.toFun (Mor.comp _ (pairCurve x y)) () =
        (X k).subst (Mor.toFun (pairCurve x y)) from rfl, subst_X (Mor.hasSubst (pairCurve x y))]
      fin_cases k <;> rfl)
  have e0 : ev Q x = Mor.comp (Hom.toMor (projHom 0 : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) (hp 0)).symm.trans
      (app_comp Q (F := ga2 A) (G := ga A) (projHom 0) (pairCurve x y))
  have e1 : ev Q y = Mor.comp (Hom.toMor (projHom 1 : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) (hp 1)).symm.trans
      (app_comp Q (F := ga2 A) (G := ga A) (projHom 1) (pairCurve x y))
  have es : ev Q (x + y) = Mor.comp (Hom.toMor (sumHom : Hom (addLaw A (Fin 2)) (addLaw A Unit)))
      (NatTrans.app Q (ga2 A) (pairCurve x y)) :=
    (congrArg (ev Q) hs).trans (app_comp Q (F := ga2 A) (G := ga A) sumHom (pairCurve x y))
  rw [e0, e1, es]
  exact sum_comp _

/-- `Cart(A)` acts on `𝒞(𝔾̂_a; A)` by evaluation, `Q • γ = Q_{𝔾̂_a}(γ)`. -/
instance : DistribMulAction (FGA.CartierRing.{u, 0} A) (GaCurve A) where
  smul := ev
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero Q := by
    have h := ev_add Q 0 0
    rw [add_zero] at h
    exact (add_eq_left.mp h.symm)
  smul_add := ev_add

end Additive

end GaCartierModel
