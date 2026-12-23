import Canon.AlgebraicTopology.ComplexOriented.QuillenFormalGroup
import Canon.AlgebraicTopology.Chromatic.Landweber
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra.Sanity
import Canon.Lemmas.ComplementaryLemmas.TreePair

noncomputable section

universe u

open CategoryTheory Opposite TopPair

namespace QuillenFormalGroupSanity

/-- The zero theory, a helper for the degenerate cases. -/
def zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- Degenerate: the zero spectrum is even periodic (`π_* = 0 = 0[u^{±1}]`). -/
theorem zeroTheory_isEvenPeriodic : zeroTheory.{u}.IsEvenPeriodic :=
  ⟨fun _ _ => inferInstanceAs (Subsingleton PUnit), ⟨0, 0, rfl, rfl⟩⟩

/-- Characterisation: an even periodic spectrum has `π₁A = A⁻¹(∗) = 0`. -/
theorem subsingleton_coeff_neg_one (T : MultiplicativeCohomologyTheory.{u})
    (h : T.IsEvenPeriodic) : Subsingleton (T.coeff (-1)) :=
  h.1 (-1) ⟨-1, by norm_num⟩

/-- Characterisation: `π₂A` is free of rank one over `π₀A` on a unit `u`: every `y ∈ π₂A` is
`a · u` for some `a ∈ π₀A`. -/
theorem exists_generator (T : MultiplicativeCohomologyTheory.{u}) (h : T.IsEvenPeriodic) :
    ∃ u : T.coeff (-2), ∀ y : T.coeff (-2), ∃ a : T.coeff 0, T.mul _ (zero_add (-2)) a u = y := by
  obtain ⟨-, β, β', -, h2⟩ := h
  refine ⟨β, fun y => ⟨T.mul _ (by norm_num : (-2 : ℤ) + 2 = 0) y β', ?_⟩⟩
  rw [T.mul_assoc _ (by norm_num : (-2 : ℤ) + 2 = 0) (zero_add (-2))
    (by norm_num : (2 : ℤ) + -2 = 0) (by norm_num : (-2 : ℤ) + 0 = -2), h2, T.mul_one]

/-- Characterisation (additivity and unit): `πₙC_*(S⁰; A) = πₙC_*(∗ ⊔ ∗; A)` is two copies of
`πₙC_*(∗; A) = πₙA`. -/
theorem homotopyGroup_chains_two_points {P : Operad.EInfinityPair.{u}}
    {A : EInfinityRingSpace P} (H : A.HomologyCoalgebraFunctor) (n : ℤ) :
    Nonempty ((H.chains.obj (TopCat.of (TopCat.of PUnit.{u + 1} ⊕
        TopCat.of PUnit.{u + 1}))).homotopyGroup n ≃
      (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup n ×
        (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup n) :=
  ⟨(Equiv.ofBijective _ (H.additive _ _ n)).symm⟩

/-- Characterisation (sphere law): if `π₀A ≠ 0`, then `πₘ` of the collapse
`C_*(Sᵐ; A) → C_*(∗; A)` is not injective (its kernel is `π₀A`); this excludes the non-model
`X ↦ (A if X ≠ ∅, 0 if X = ∅)`, whose collapse is the identity. -/
theorem not_injective_collapse {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}
    (H : A.HomologyCoalgebraFunctor) (m : ℕ)
    [Nontrivial ((H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0)] :
    ¬ Function.Injective (EInfinityRingSpace.RingSpaceHomotopyModule.homotopyGroupMap
      (H.chains.map (TopCat.ofHom (ContinuousMap.const (ULift.{u}
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) PUnit.unit.{u + 1}))) m) := by
  intro hinj
  obtain ⟨e⟩ := H.sphere m m
  rw [sub_self] at e
  obtain ⟨a, b, hab⟩ := exists_pair_ne ((H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0)
  exact hab (e.symm.injective (Subtype.ext (hinj (((e.symm a).2).trans (e.symm b).2.symm))))

section HomotopyGroupMap

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

open EInfinityRingSpace

/-- Characterisation: `πₙ` is a functor, `πₙ(𝟙) = id`. -/
theorem homotopyGroupMap_id (M : A.RingSpaceHomotopyModule) (n : ℤ) :
    RingSpaceHomotopyModule.homotopyGroupMap (𝟙 M) n = id :=
  funext fun a => Quotient.inductionOn' a fun _ => rfl

/-- Characterisation: `πₙ` is a functor, `πₙ(f ≫ g) = πₙg ∘ πₙf`. -/
theorem homotopyGroupMap_comp {M N L : A.RingSpaceHomotopyModule} (f : M ⟶ N) (g : N ⟶ L)
    (n : ℤ) : RingSpaceHomotopyModule.homotopyGroupMap (f ≫ g) n =
      RingSpaceHomotopyModule.homotopyGroupMap g n ∘ RingSpaceHomotopyModule.homotopyGroupMap f n :=
  funext fun a => Quotient.inductionOn' a fun _ => rfl

/-- Characterisation: `πₙf` is multiplicative, `πₙf(a · b) = πₙf(a) · πₙf(b)` (a group
homomorphism, so the kernel in the sphere law is a subgroup). -/
theorem homotopyGroupMap_mul {M N : A.RingSpaceHomotopyModule} (f : M ⟶ N) (n : ℤ)
    (a b : M.homotopyGroup n) :
    RingSpaceHomotopyModule.homotopyGroupMap f n (a * b) =
      RingSpaceHomotopyModule.homotopyGroupMap f n a *
        RingSpaceHomotopyModule.homotopyGroupMap f n b := by
  induction a using Quotient.inductionOn' with | h p => ?_
  induction b using Quotient.inductionOn' with | h q => ?_
  have h1 := @HomotopyGroup.mul_spec (Fin (n.toNat + 2)) _ _ (M.seq.base ((-n).toNat + 2)) _ _
    0 p q
  have h2 := @HomotopyGroup.mul_spec (Fin (n.toNat + 2)) _ _ (N.seq.base ((-n).toNat + 2)) _ _
    0 ⟨(f.app _).comp p.1, fun t ht => by rw [ContinuousMap.comp_apply, p.2 t ht, f.app_base]⟩
    ⟨(f.app _).comp q.1, fun t ht => by rw [ContinuousMap.comp_apply, q.2 t ht, f.app_base]⟩
  refine (congrArg (RingSpaceHomotopyModule.homotopyGroupMap f n) h1).trans
    (Eq.trans ?_ h2.symm)
  refine congrArg _ (Subtype.ext (ContinuousMap.ext fun t => ?_))
  change (f.app _) (GenLoop.transAt 0 q p t) = GenLoop.transAt 0 _ _ t
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split_ifs <;> rfl

/-- `πₙf(1) = 1`. -/
theorem homotopyGroupMap_one {M N : A.RingSpaceHomotopyModule} (f : M ⟶ N) (n : ℤ) :
    RingSpaceHomotopyModule.homotopyGroupMap f n 1 = 1 :=
  congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => f.app_base _))

/-- `πₙf` as a group homomorphism. -/
def homotopyGroupHom {M N : A.RingSpaceHomotopyModule} (f : M ⟶ N) (n : ℤ) :
    M.homotopyGroup n →* N.homotopyGroup n :=
  MonoidHom.mk' (RingSpaceHomotopyModule.homotopyGroupMap f n) (homotopyGroupMap_mul f n)

/-- `πₙ` of an identification `M = N` is injective. -/
theorem homotopyGroupMap_eqToHom_injective {M N : A.RingSpaceHomotopyModule} (h : M = N)
    (n : ℤ) : Function.Injective (RingSpaceHomotopyModule.homotopyGroupMap (eqToHom h) n) :=
  Function.LeftInverse.injective (g := RingSpaceHomotopyModule.homotopyGroupMap (eqToHom h.symm) n)
    fun a => by
      rw [← Function.comp_apply (f := RingSpaceHomotopyModule.homotopyGroupMap _ n),
        ← homotopyGroupMap_comp, eqToHom_trans, eqToHom_refl, homotopyGroupMap_id, id]

/-- A coalgebra read over `R` through an equation of triples keeps an injective
identification. -/
theorem injective_of_sigma_eq {R S : A.Pi0Ring} {M : A.RingSpaceHomotopyModule}
    {K : FlatCocommCoalgCat.{u, u} S.ring} {K' : FlatCocommCoalgCat.{u, u} R.ring}
    {e : K.obj → M.homotopyGroup 0} {e' : K'.obj → M.homotopyGroup 0}
    (h : (⟨S, K, e⟩ : Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
      K.obj → M.homotopyGroup 0) = ⟨R, K', e'⟩) (he : Function.Injective e) :
    Function.Injective e' := by
  cases h
  exact he

/-- A coalgebra read over `R` through an equation of triples keeps a bijective counit. -/
theorem bijective_counit_of_sigma_eq {R S : A.Pi0Ring} {M : A.RingSpaceHomotopyModule}
    {K : FlatCocommCoalgCat.{u, u} S.ring} {K' : FlatCocommCoalgCat.{u, u} R.ring}
    {e : K.obj → M.homotopyGroup 0} {e' : K'.obj → M.homotopyGroup 0}
    (h : (⟨S, K, e⟩ : Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
      K.obj → M.homotopyGroup 0) = ⟨R, K', e'⟩)
    (hb : Function.Bijective (Coalgebra.counit (R := S.ring) (A := K.obj))) :
    Function.Bijective (Coalgebra.counit (R := R.ring) (A := K'.obj)) := by
  cases h
  exact hb

end HomotopyGroupMap

section Laws

variable {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}

open EInfinityRingSpace

/-- Characterisation (Mayer–Vietoris): for an open cover `X = U ∪ V` with `πₙC_*(U ∩ V; A) = 0`,
`(a, b) ↦ jU a · jV b`, `πₙC_*(U; A) × πₙC_*(V; A) → πₙC_*(X; A)`, is injective. -/
theorem injective_of_subsingleton_inter (H : A.HomologyCoalgebraFunctor) (X : TopCat.{u})
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℤ)
    [Subsingleton ((H.chains.obj (TopCat.of (U ∩ V : Set X))).homotopyGroup n)] :
    Function.Injective fun p :
        (H.chains.obj (TopCat.of U)).homotopyGroup n ×
          (H.chains.obj (TopCat.of V)).homotopyGroup n =>
      RingSpaceHomotopyModule.homotopyGroupMap (H.chains.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X)) n p.1 *
        RingSpaceHomotopyModule.homotopyGroupMap (H.chains.map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)) n p.2 := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h' : homotopyGroupHom (H.chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X)) n a *
      homotopyGroupHom (H.chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)) n b =
      homotopyGroupHom (H.chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of U ⟶ X)) n a' *
      homotopyGroupHom (H.chains.map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of V ⟶ X)) n b' := h
  obtain ⟨c, hc1, hc2⟩ := H.mayerVietoris X U V hU hV hUV n (a * a'⁻¹) (b * b'⁻¹) (by
    change homotopyGroupHom _ n (a * a'⁻¹) * homotopyGroupHom _ n (b * b'⁻¹) = 1
    rw [map_mul, map_inv, map_mul, map_inv, mul_mul_mul_comm, ← mul_inv, h', mul_inv_cancel])
  rw [Subsingleton.elim c 1, homotopyGroupMap_one] at hc1 hc2
  exact Prod.ext (mul_inv_eq_one.1 hc1.symm) (mul_inv_eq_one.1 (inv_eq_one.1 hc2.symm))

/-- Characterisation (naturality on `π₀`, the counit law): read over `R`, the counit of
`C_*(X; A)` is the counit of `C_*(∗; A)` after `π₀` of the collapse `X → ∗`. -/
theorem counit_eq_counit_collapse (H : A.HomologyCoalgebraFunctor) (X : TopCat.{u})
    (hX : (H.coalg X).Dom) (hP : (H.coalg (TopCat.of PUnit.{u + 1})).Dom)
    (KX KP : FlatCocommCoalgCat.{u, u} H.pi0Ring.ring)
    (eX : KX.obj → (H.chains.obj X).homotopyGroup 0)
    (eP : KP.obj → (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0)
    (hKX : (⟨_, _, RingSpaceHomotopyModule.homotopyGroupMap (eqToHom (H.coalg_toModule X hX)) 0 ∘
        ((H.coalg X).get hX).pi0Equiv⟩ : Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
          K.obj → (H.chains.obj X).homotopyGroup 0) = ⟨H.pi0Ring, KX, eX⟩)
    (hKP : (⟨_, _, RingSpaceHomotopyModule.homotopyGroupMap
        (eqToHom (H.coalg_toModule _ hP)) 0 ∘ ((H.coalg _).get hP).pi0Equiv⟩ :
          Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
            K.obj → (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0) =
          ⟨H.pi0Ring, KP, eP⟩)
    (x : KX.obj) (y : KP.obj)
    (hxy : eP y = RingSpaceHomotopyModule.homotopyGroupMap
      (H.chains.map (TopCat.ofHom (ContinuousMap.const X PUnit.unit))) 0 (eX x)) :
    Coalgebra.counit (R := H.pi0Ring.ring) x = Coalgebra.counit (R := H.pi0Ring.ring) y := by
  obtain ⟨g, hg⟩ := H.coalg_natural (TopCat.ofHom (ContinuousMap.const X PUnit.unit)) hX hP
    KX KP eX eP hKX hKP
  have hinj : Function.Injective eP := injective_of_sigma_eq hKP
    ((homotopyGroupMap_eqToHom_injective _ 0).comp (Equiv.injective _))
  rw [← hinj ((hg x).trans hxy.symm)]
  exact (congrArg (fun φ => φ x) g.hom.toCoalgHom.counit_comp).symm

/-- Characterisation (counit at the point): read over `R`, the counit `π₀C_*(∗; A) → π₀A` is a
bijection (the identification `C_*(∗; A) = A` on `π₀`). -/
theorem bijective_counit_point (H : A.HomologyCoalgebraFunctor)
    (hP : (H.coalg (TopCat.of PUnit.{u + 1})).Dom) (KP : FlatCocommCoalgCat.{u, u} H.pi0Ring.ring)
    (eP : KP.obj → (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0)
    (hKP : (⟨_, _, RingSpaceHomotopyModule.homotopyGroupMap
        (eqToHom (H.coalg_toModule _ hP)) 0 ∘ ((H.coalg _).get hP).pi0Equiv⟩ :
          Σ S : A.Pi0Ring, Σ K : FlatCocommCoalgCat.{u, u} S.ring,
            K.obj → (H.chains.obj (TopCat.of PUnit.{u + 1})).homotopyGroup 0) =
          ⟨H.pi0Ring, KP, eP⟩) :
    Function.Bijective (Coalgebra.counit (R := H.pi0Ring.ring) (A := KP.obj)) :=
  bijective_counit_of_sigma_eq hKP (H.counit_point hP)

end Laws

variable {A : Type u} [CommRing A]

/-- For a polynomial law `F = p`, `F(x, y) = p(x, y)`. -/
theorem evalNilpotent_eq_aeval {B : Type u} [CommRing B] [Algebra A B] (F : FormalGroup A)
    (p : MvPolynomial (Fin 2) A) (hp : F.toPowerSeries = p) (x y : B) :
    F.evalNilpotent x y = MvPolynomial.aeval ![x, y] p := by
  have hsub : Function.support (fun d : Fin 2 →₀ ℕ =>
      algebraMap A B (MvPowerSeries.coeff d F.toPowerSeries) * (x ^ d 0 * y ^ d 1)) ⊆
        ↑p.support := by
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    exact hd (by rw [hp, MvPolynomial.coeff_coe, h0, map_zero, zero_mul])
  rw [FormalGroup.evalNilpotent, finsum_eq_sum_of_support_subset _ hsub, MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, MvPolynomial.coeff_coe, Fin.prod_univ_two]
  rfl

/-- For `F = 𝔾ₐ`, `x +_F y` is the ordinary sum on the nilradical. -/
theorem add_additive {B : Type u} [CommRing B] [Algebra A B]
    (x y : (FormalGroup.𝔾ₐ (R := A)).NilpotentPoint B) : (x + y).1 = x.1 + y.1 := by
  change FormalGroup.evalNilpotent _ _ _ = _
  rw [evalNilpotent_eq_aeval _ (MvPolynomial.X 0 + MvPolynomial.X 1)
    (by simp [MvPolynomial.coe_add, MvPolynomial.coe_X])]
  simp

/-- Test (𝔾ₘ): for `F(X, Y) = X + Y + XY`, `x +_F y = x + y + xy`; the law is not ignored. -/
theorem add_multiplicative {B : Type u} [CommRing B] [Algebra A B]
    (x y : (FormalGroup.𝔾ₘ (R := A)).NilpotentPoint B) : (x + y).1 = x.1 + y.1 + x.1 * y.1 := by
  change FormalGroup.evalNilpotent _ _ _ = _
  rw [evalNilpotent_eq_aeval _ (MvPolynomial.X 0 + MvPolynomial.X 1 +
    MvPolynomial.X 0 * MvPolynomial.X 1)
    (by simp [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_X])]
  simp

/-- Over a reduced algebra (`n(B) = 0`) the formal group is trivial. -/
theorem subsingleton_of_isReduced (F : FormalGroup A) (B : Type u) [CommRing B] [IsReduced B] :
    Subsingleton (F.NilpotentPoint B) :=
  ⟨fun x y => Subtype.ext (x.2.eq_zero.trans y.2.eq_zero.symm)⟩

/-- Characterisation: a point of `Spf A⁰(X)` sends every reduced class to a nilpotent element
(for `ℂP^∞` with a coordinate `x`: the point is `x ↦ n(B)`). -/
theorem isNilpotent_apply_of_mem_ker (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u})
    (x₀ : TopCat.of PUnit.{u + 1} ⟶ X) (B : CommAlgCat.{u} (T.coeff 0))
    (φ : (T.formalSpectrum X x₀).obj B) (a : T.DegreeZero X)
    (ha : a ∈ RingHom.ker (T.degreeZeroMap x₀)) : IsNilpotent (φ.1 a) := by
  obtain ⟨n, hn⟩ := φ.2
  exact ⟨n, by rw [← map_pow]; exact (RingHom.mem_ker).1 (hn (Ideal.pow_mem_pow ha n))⟩

/-- Characterisation: `A⁰(X)` here is `Chromatic.Landweber`'s `H 0 X`. -/
theorem degreeZero_eq_H (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u}) :
    T.DegreeZero X = T.H 0 X :=
  rfl

/-- Characterisation: the ring `A⁰(X)` here is `Chromatic.Landweber`'s `ring`. -/
theorem degreeZeroCommRing_eq_ring (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u}) :
    T.degreeZeroCommRing X = T.ring X :=
  rfl

/-- Characterisation: `f^*` here is `Chromatic.Landweber`'s `pullback f`. -/
theorem degreeZeroMap_eq_pullback (T : MultiplicativeCohomologyTheory.{u}) {X Y : TopCat.{u}}
    (f : X ⟶ Y) : T.degreeZeroMap f = T.pullback f :=
  rfl

/-- Characterisation: `A⁰` is a contravariant functor, `𝟙^* = id`. -/
theorem degreeZeroMap_id (T : MultiplicativeCohomologyTheory.{u}) (X : TopCat.{u}) :
    T.degreeZeroMap (𝟙 X) = RingHom.id _ := by
  ext a
  change AddCommGrpCat.Hom.hom ((incl.op ⋙ T.A 0).map (𝟙 X).op) a = a
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Characterisation: `A⁰` is a contravariant functor, `(g ∘ f)^* = f^* ∘ g^*`. -/
theorem degreeZeroMap_comp (T : MultiplicativeCohomologyTheory.{u}) {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.degreeZeroMap (f ≫ g) = (T.degreeZeroMap f).comp (T.degreeZeroMap g) := by
  ext a
  change AddCommGrpCat.Hom.hom ((incl.op ⋙ T.A 0).map (f ≫ g).op) a =
    AddCommGrpCat.Hom.hom ((incl.op ⋙ T.A 0).map f.op)
      (AddCommGrpCat.Hom.hom ((incl.op ⋙ T.A 0).map g.op) a)
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Characterisation: at `∗` based at `𝟙`, the augmentation ideal is `0`, so every algebra map
`A⁰(∗) → B` is a point of `Spf A⁰(∗)`. -/
theorem exists_formalSpectrum_point (T : MultiplicativeCohomologyTheory.{u})
    (B : CommAlgCat.{u} (T.coeff 0))
    (φ : T.DegreeZero (TopCat.of PUnit.{u + 1}) →ₐ[T.coeff 0] B) :
    ∃ p : (T.formalSpectrum (TopCat.of PUnit.{u + 1}) (𝟙 _)).obj B, p.1 = φ := by
  refine ⟨⟨φ, 1, fun a ha => ?_⟩, rfl⟩
  rw [pow_one, RingHom.mem_ker, degreeZeroMap_id] at ha
  rw [RingHom.mem_ker, show a = 0 from ha, map_zero]

/-- Degenerate: over the zero spectrum every value of a classical Quillen formal group is trivial
(`A⁰(ℂP^∞) = 0` and every `π₀A = 0`-algebra is `0`). -/
theorem subsingleton_zeroTheory
    {μ : TopCat.of (TopCat.infiniteComplexProjectiveSpace.{u} ×
      TopCat.infiniteComplexProjectiveSpace.{u}) ⟶ TopCat.infiniteComplexProjectiveSpace.{u}}
    (G : zeroTheory.{u}.ClassicalQuillenFormalGroup μ)
    (B : CommAlgCat.{u} (zeroTheory.{u}.coeff 0)) : Subsingleton (G.toFunctor.obj B) := by
  have : Subsingleton (zeroTheory.{u}.coeff 0) := inferInstanceAs (Subsingleton PUnit)
  have h01 : (0 : B) = 1 := by
    rw [← map_zero (algebraMap (zeroTheory.{u}.coeff 0) B),
      ← map_one (algebraMap (zeroTheory.{u}.coeff 0) B)]
    exact congrArg _ (Subsingleton.elim _ _)
  have := subsingleton_of_zero_eq_one h01
  exact ⟨fun g h => (G.iso.app B).toEquiv.injective
    (Subtype.ext (AlgHom.ext fun _ => Subsingleton.elim _ _))⟩

/-- Non-instance: with the first projection in place of the tensor-product map, the induced sum
is `g + h = g`, so the only classical Quillen formal group is the trivial one. -/
theorem subsingleton_of_fst (T : MultiplicativeCohomologyTheory.{u})
    (G : T.ClassicalQuillenFormalGroup (TopCat.ofHom .fst)) (B : CommAlgCat.{u} (T.coeff 0)) :
    Subsingleton (G.toFunctor.obj B) := by
  have key : ∀ g h : G.toFunctor.obj B, g + h = g := fun g h => by
    obtain ⟨χ, h1, -, h3⟩ := G.add_eq B g h
    apply (G.iso.app B).toEquiv.injective
    exact Subtype.ext (AlgHom.ext fun a => RingHom.congr_fun (h3.trans h1) a)
  exact ⟨fun g h => by rw [add_eq_left.1 (key 0 g), add_eq_left.1 (key 0 h)]⟩

/-- Over the zero spectrum (`π₀A = 0`) every `π₀A`-algebra is the zero ring. -/
theorem subsingleton_zeroTheory_alg (B : CommAlgCat.{u} (zeroTheory.{u}.coeff 0)) :
    Subsingleton B := by
  have : Subsingleton (zeroTheory.{u}.coeff 0) := inferInstanceAs (Subsingleton PUnit)
  have h01 : (0 : B) = 1 := by
    rw [← map_zero (algebraMap (zeroTheory.{u}.coeff 0) B),
      ← map_one (algebraMap (zeroTheory.{u}.coeff 0) B)]
    exact congrArg _ (Subsingleton.elim _ _)
  exact subsingleton_of_zero_eq_one h01

/-- The point `A⁰(X) → B = 0` of `Spf A⁰(X)` over the zero spectrum. -/
def zeroTheoryPoint (X : TopCat.{u}) (x₀ : TopCat.of PUnit.{u + 1} ⟶ X)
    (B : CommAlgCat.{u} (zeroTheory.{u}.coeff 0)) :
    (zeroTheory.{u}.formalSpectrum X x₀).obj B :=
  haveI := subsingleton_zeroTheory_alg B
  ⟨{ toFun := fun _ => 0
     map_one' := Subsingleton.elim _ _
     map_mul' := fun _ _ => Subsingleton.elim _ _
     map_zero' := rfl
     map_add' := fun _ _ => Subsingleton.elim _ _
     commutes' := fun _ => Subsingleton.elim _ _ },
    0, fun _ _ => (RingHom.mem_ker).2 (Subsingleton.elim _ _)⟩

/-- Over the zero spectrum `Spf A⁰(X)(B)` is a single point. -/
theorem zeroTheoryPoint_eq (X : TopCat.{u}) (x₀ : TopCat.of PUnit.{u + 1} ⟶ X)
    (B : CommAlgCat.{u} (zeroTheory.{u}.coeff 0)) (φ : (zeroTheory.{u}.formalSpectrum X x₀).obj B) :
    φ = zeroTheoryPoint X x₀ B :=
  haveI := subsingleton_zeroTheory_alg B
  Subtype.ext (AlgHom.ext fun _ => Subsingleton.elim _ _)

/-- `ℓ² = ℓ²(ℕ, ℂ)`. -/
local notation "ℓ²" => lp (fun _ : ℕ => ℂ) 2

/-- The coordinates of `v ⊗ w`, indexed along `Nat.pair : ℕ × ℕ ≃ ℕ`. -/
def segreFun (v w : ℓ²) (n : ℕ) : ℂ := v (Nat.unpair n).1 * w (Nat.unpair n).2

/-- `‖v ⊗ w‖² = ‖v‖² ‖w‖²` coordinatewise, as a sum over `ℕ × ℕ`. -/
theorem hasSum_segreFun (v w : ℓ²) :
    HasSum (fun n => ‖segreFun v w n‖ ^ (2 : ℝ)) (‖v‖ ^ (2 : ℝ) * ‖w‖ ^ (2 : ℝ)) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have hv := (lp.memℓp v).summable hp
  have hw := (lp.memℓp w).summable hp
  simp only [ENNReal.toReal_ofNat] at hv hw
  have hvw := hv.mul_of_nonneg hw (fun _ => by positivity) (fun _ => by positivity)
  have key : (fun n => ‖segreFun v w n‖ ^ (2 : ℝ)) =
      (fun z : ℕ × ℕ => ‖v z.1‖ ^ (2 : ℝ) * ‖w z.2‖ ^ (2 : ℝ)) ∘ Nat.pairEquiv.symm := by
    funext n
    simp [segreFun, mul_pow]
  rw [key, Nat.pairEquiv.symm.hasSum_iff]
  have e := hv.tsum_mul_tsum hw hvw
  have nv := lp.norm_rpow_eq_tsum hp v
  have nw := lp.norm_rpow_eq_tsum hp w
  simp only [ENNReal.toReal_ofNat] at nv nw
  rw [nv, nw, e]
  exact hvw.hasSum

theorem memℓp_segreFun (v w : ℓ²) : Memℓp (segreFun v w) 2 :=
  memℓp_gen (by simpa using (hasSum_segreFun v w).summable)

/-- `v ⊗ w ∈ ℓ²`. -/
def segre (v w : ℓ²) : ℓ² := ⟨segreFun v w, memℓp_segreFun v w⟩

@[simp] theorem segre_apply (v w : ℓ²) (n : ℕ) :
    segre v w n = v (Nat.unpair n).1 * w (Nat.unpair n).2 := rfl

theorem norm_segre (v w : ℓ²) : ‖segre v w‖ = ‖v‖ * ‖w‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := (lp.norm_rpow_eq_tsum hp (segre v w)).trans (hasSum_segreFun v w).tsum_eq
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-- `(v, w) ↦ v ⊗ w` is bounded bilinear. -/
theorem isBoundedBilinearMap_segre :
    IsBoundedBilinearMap ℂ (fun p : ℓ² × ℓ² => segre p.1 p.2) where
  add_left _ _ _ := lp.ext (funext fun _ => by simp [add_mul])
  smul_left _ _ _ := lp.ext (funext fun _ => by simp [mul_assoc])
  add_right _ _ _ := lp.ext (funext fun _ => by simp [mul_add])
  smul_right _ _ _ := lp.ext (funext fun _ => by simp [mul_left_comm])
  bound := ⟨1, one_pos, fun v w => by rw [norm_segre, one_mul]⟩

theorem continuous_segre : Continuous (fun p : ℓ² × ℓ² => segre p.1 p.2) :=
  isBoundedBilinearMap_segre.continuous

theorem segre_ne_zero {v w : ℓ²} (hv : v ≠ 0) (hw : w ≠ 0) : segre v w ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_segre, norm_zero] at this
  rcases mul_eq_zero.1 this with h' | h'
  · exact hv (norm_eq_zero.1 h')
  · exact hw (norm_eq_zero.1 h')

/-- The setoid of `ℂP^∞ = ℙ(ℓ²)`. -/
abbrev projSetoid : Setoid {v : ℓ² // v ≠ 0} := projectivizationSetoid ℂ ℓ²

/-- `ℓ² ∖ 0 → ℙ(ℓ²)` is an open quotient map (a quotient by `ℂˣ`). -/
theorem isOpenQuotientMap_projMk : IsOpenQuotientMap (Quotient.mk projSetoid) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU => ?_⟩
  show IsOpen (Quotient.mk projSetoid ⁻¹' (Quotient.mk projSetoid '' U))
  have : Quotient.mk projSetoid ⁻¹' (Quotient.mk projSetoid '' U) =
      ⋃ c : ℂˣ, (fun v : {v : ℓ² // v ≠ 0} => (⟨c • v.1, (smul_ne_zero_iff_ne c).2 v.2⟩ :
        {v : ℓ² // v ≠ 0})) ⁻¹' U := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, huv⟩
      obtain ⟨c, hc⟩ := Quotient.exact huv.symm
      refine ⟨c⁻¹, ?_⟩
      convert hu using 1
      exact Subtype.ext (by simp only [← show c • u.1 = v.1 from hc, inv_smul_smul])
    · rintro ⟨c, hc⟩
      exact ⟨_, hc, Quotient.sound ⟨c, rfl⟩⟩
  rw [this]
  exact isOpen_iUnion fun c => hU.preimage
    (((continuous_const_smul (c : ℂ)).comp continuous_subtype_val).subtype_mk fun v =>
      (smul_ne_zero_iff_ne c).2 v.2)

/-- `ℙ(ℓ²)`, the carrier of `ℂP^∞` before `ULift`. -/
abbrev ProjSpace : Type := Quotient projSetoid

theorem segre_smul_smul (c d : ℂ) (v w : ℓ²) : segre (c • v) (d • w) = (c * d) • segre v w :=
  lp.ext (funext fun _ => by
    simp only [segre_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring)

/-- The Segre map `([v], [w]) ↦ [v ⊗ w]` on `ℙ(ℓ²) × ℙ(ℓ²)`. -/
def segreProj (p : ProjSpace × ProjSpace) : ProjSpace :=
  Quotient.lift₂ (s₁ := projSetoid) (s₂ := projSetoid)
    (fun v w => Quotient.mk projSetoid ⟨segre v.1 w.1, segre_ne_zero v.2 w.2⟩)
    (fun a₁ a₂ b₁ b₂ ⟨c, hc⟩ ⟨d, hd⟩ => Quotient.sound ⟨c * d, by
      change c • b₁.1 = a₁.1 at hc
      change d • b₂.1 = a₂.1 at hd
      change ((c * d : ℂˣ) : ℂ) • segre b₁.1 b₂.1 = segre a₁.1 a₂.1
      rw [← hc, ← hd, Units.smul_def, Units.smul_def, segre_smul_smul, Units.val_mul]⟩) p.1 p.2

theorem continuous_segreProj : Continuous segreProj :=
  (isOpenQuotientMap_projMk.prodMap isOpenQuotientMap_projMk).continuous_comp_iff.1
    (continuous_quot_mk.comp ((continuous_segre.comp
      (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _))

/-- The Segre (tensor-product) map `μ : ℂP^∞ × ℂP^∞ → ℂP^∞`, `([v], [w]) ↦ [v ⊗ w]`, with
`ℓ² ⊗ ℓ² = ℓ²(ℕ × ℕ) ≅ ℓ²` along `Nat.pair`. -/
def segreMap : TopCat.of (TopCat.infiniteComplexProjectiveSpace.{u} ×
    TopCat.infiniteComplexProjectiveSpace.{u}) ⟶ TopCat.infiniteComplexProjectiveSpace.{u} :=
  TopCat.ofHom ⟨fun x : ULift.{u} ProjSpace × ULift.{u} ProjSpace =>
    ULift.up (segreProj (x.1.down, x.2.down)),
    continuous_uliftUp.comp (continuous_segreProj.comp
      (continuous_uliftDown.prodMap continuous_uliftDown))⟩

/-- A vector `w` with `a · (c ⊗ w)ₙ + b · wₙ = 0` for all `n`, `a + b = 1`, `c` a `0/1`
pattern whose `1`s re-index `w` downwards and hit every index, vanishes. -/
theorem eq_zero_of_line {c w : ℕ → ℂ} {src emb : ℕ → ℕ} {a b : ℂ} (hab : a + b = 1)
    (hc : ∀ n, c n = 0 ∨ c n = 1) (hsrc : ∀ n, src n ≤ n)
    (hemb : ∀ k, c (emb k) = 1 ∧ src (emb k) = k)
    (h : ∀ n, a * (c n * w (src n)) + b * w n = 0) (k : ℕ) : w k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hb : b * w k = 0 := by
    rcases hc k with h0 | h1
    · simpa [h0] using h k
    · rcases (hsrc k).lt_or_eq with hlt | heq
      · simpa [h1, ih _ hlt] using h k
      · have := h k
        rw [h1, heq, one_mul, ← add_mul, hab, one_mul] at this
        simp [this]
  rcases mul_eq_zero.1 hb with hb0 | hw
  · have := h (emb k)
    rw [(hemb k).1, (hemb k).2, hb0, one_mul, zero_mul, add_zero] at this
    have ha : a = 1 := by simpa [hb0] using hab
    simpa [ha] using this
  · exact hw

/-- The straight-line vector `(1 - t) V w + t w`. -/
def lineVec (V : ℓ² → ℓ²) (t : unitInterval) (w : ℓ²) : ℓ² :=
  ((1 - (t : ℝ) : ℝ) : ℂ) • V w + ((t : ℝ) : ℂ) • w

/-- `[w] ↦ [(1 - t) V w + t w]` on `ℙ(ℓ²)`, for `V` homogeneous and the line nonzero. -/
def lineProj (V : ℓ² → ℓ²) (hV : ∀ (c : ℂ) w, V (c • w) = c • V w)
    (hne : ∀ t w, w ≠ 0 → lineVec V t w ≠ 0) (p : unitInterval × ProjSpace) : ProjSpace :=
  Quotient.lift (s := projSetoid)
    (fun w => Quotient.mk projSetoid ⟨lineVec V p.1 w.1, hne p.1 w.1 w.2⟩)
    (fun a b ⟨c, hc⟩ => Quotient.sound ⟨c, by
      change c • b.1 = a.1 at hc
      change (c : ℂ) • lineVec V p.1 b.1 = lineVec V p.1 a.1
      rw [← hc, Units.smul_def, lineVec, lineVec, hV, smul_add, smul_comm (c : ℂ),
        smul_comm (c : ℂ)]⟩) p.2

theorem continuous_lineProj (V : ℓ² → ℓ²) (hV : ∀ (c : ℂ) w, V (c • w) = c • V w)
    (hne : ∀ t w, w ≠ 0 → lineVec V t w ≠ 0) (hc : Continuous V) :
    Continuous (lineProj V hV hne) :=
  (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_projMk).continuous_comp_iff.1
    (continuous_quot_mk.comp (Continuous.subtype_mk (by unfold lineVec; fun_prop) _))

/-- A map `f` of `ℂP^∞` induced by `V` is homotopic to the identity when the straight
line from `V w` to `w` avoids `0`. -/
theorem homotopic_id_of_line (V : ℓ² → ℓ²) (hV : ∀ (c : ℂ) w, V (c • w) = c • V w)
    (hne : ∀ t w, w ≠ 0 → lineVec V t w ≠ 0) (hc : Continuous V)
    (f : C(TopCat.infiniteComplexProjectiveSpace.{u}, TopCat.infiniteComplexProjectiveSpace.{u}))
    (hf : ∀ w : {v : ℓ² // v ≠ 0}, (f ⟨Quotient.mk projSetoid w⟩).down =
      Quotient.mk projSetoid ⟨lineVec V 0 w.1, hne 0 w.1 w.2⟩) :
    f.Homotopic (ContinuousMap.id _) :=
  ⟨{ toFun := fun p : unitInterval × ULift.{u} ProjSpace =>
        ULift.up (lineProj V hV hne (p.1, p.2.down))
     continuous_toFun := continuous_uliftUp.comp ((continuous_lineProj V hV hne hc).comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
     map_zero_left := fun x => by
        obtain ⟨q⟩ := x
        induction q using Quotient.inductionOn with
        | h w => exact congrArg ULift.up (hf w).symm
     map_one_left := fun x => by
        obtain ⟨q⟩ := x
        induction q using Quotient.inductionOn with
        | h w => exact congrArg ULift.up (congrArg (Quotient.mk projSetoid)
          (Subtype.ext (by simp [lineVec]))) }⟩

/-- The base vector `e₀` of `ℓ²`, spanning the base point of `ℂP^∞`. -/
abbrev e₀ : ℓ² := lp.single 2 0 (1 : ℂ)

theorem e₀_apply_cases (n : ℕ) : e₀ n = 0 ∨ e₀ n = 1 := by
  rcases eq_or_ne n 0 with rfl | h
  · exact Or.inr (lp.single_apply_self _ _ _)
  · exact Or.inl (lp.single_apply_ne _ _ _ h)

theorem lineVec_segre_left_ne_zero (t : unitInterval) (w : ℓ²) (hw : w ≠ 0) :
    lineVec (segre e₀) t w ≠ 0 := by
  intro h
  refine hw (lp.ext (funext fun k => eq_zero_of_line (c := fun n => e₀ (Nat.unpair n).1)
    (src := fun n => (Nat.unpair n).2) (emb := fun k => Nat.pair 0 k)
    (a := ((1 - (t : ℝ) : ℝ) : ℂ)) (b := ((t : ℝ) : ℂ)) (by push_cast; ring)
    (fun n => e₀_apply_cases _) Nat.unpair_right_le (fun k => ?_) (fun n => ?_) k))
  · simp [Nat.unpair_pair]
  · have := congrArg (fun v : ℓ² => v n) h
    simp only [lineVec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      segre_apply, lp.coeFn_zero, Pi.zero_apply] at this
    exact this

theorem lineVec_segre_right_ne_zero (t : unitInterval) (w : ℓ²) (hw : w ≠ 0) :
    lineVec (fun v => segre v e₀) t w ≠ 0 := by
  intro h
  refine hw (lp.ext (funext fun k => eq_zero_of_line (c := fun n => e₀ (Nat.unpair n).2)
    (src := fun n => (Nat.unpair n).1) (emb := fun k => Nat.pair k 0)
    (a := ((1 - (t : ℝ) : ℝ) : ℂ)) (b := ((t : ℝ) : ℂ)) (by push_cast; ring)
    (fun n => e₀_apply_cases _) Nat.unpair_left_le (fun k => ?_) (fun n => ?_) k))
  · simp [Nat.unpair_pair]
  · have := congrArg (fun v : ℓ² => v n) h
    simp only [lineVec, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      segre_apply, lp.coeFn_zero, Pi.zero_apply] at this
    rwa [mul_comm (w _)] at this

/-- The Segre map is unital on the left up to homotopy: `μ([e₀], -) ≃ id`. -/
theorem segreMap_unit_left : (segreMap.{u}.hom.comp ((ContinuousMap.const _
    ((TopCat.complexProjectiveLineBase ≫ TopCat.complexProjectiveLineIncl) PUnit.unit)).prodMk
      (ContinuousMap.id _))).Homotopic (ContinuousMap.id _) :=
  homotopic_id_of_line (segre e₀) (fun c w => isBoundedBilinearMap_segre.smul_right c e₀ w)
    lineVec_segre_left_ne_zero (continuous_segre.comp (continuous_const.prodMk continuous_id)) _
    fun w => congrArg (Quotient.mk projSetoid) (Subtype.ext (by simp [lineVec]))

/-- The Segre map is unital on the right up to homotopy: `μ(-, [e₀]) ≃ id`. -/
theorem segreMap_unit_right : (segreMap.{u}.hom.comp ((ContinuousMap.id _).prodMk
    (ContinuousMap.const _ ((TopCat.complexProjectiveLineBase ≫
      TopCat.complexProjectiveLineIncl) PUnit.unit)))).Homotopic (ContinuousMap.id _) :=
  homotopic_id_of_line (fun v => segre v e₀)
    (fun c w => isBoundedBilinearMap_segre.smul_left c w e₀)
    lineVec_segre_right_ne_zero (continuous_segre.comp (continuous_id.prodMk continuous_const)) _
    fun w => congrArg (Quotient.mk projSetoid) (Subtype.ext (by simp [lineVec]))

/-- Degenerate witness: the zero spectrum, the trivial group functor `B ↦ 0`
(`Spf A⁰(ℂP^∞)(B) = ∗` since `π₀A = 0`), over any `μ` unital up to homotopy (e.g. `segreMap`,
closed in `zeroQuillenSegre`). -/
def zeroTheoryQuillen
    (μ : TopCat.of (TopCat.infiniteComplexProjectiveSpace.{0} ×
      TopCat.infiniteComplexProjectiveSpace.{0}) ⟶ TopCat.infiniteComplexProjectiveSpace.{0})
    (hl : (μ.hom.comp ((ContinuousMap.const _ ((TopCat.complexProjectiveLineBase ≫
      TopCat.complexProjectiveLineIncl) PUnit.unit)).prodMk (ContinuousMap.id _))).Homotopic
        (ContinuousMap.id _))
    (hr : (μ.hom.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _
      ((TopCat.complexProjectiveLineBase ≫ TopCat.complexProjectiveLineIncl)
        PUnit.unit)))).Homotopic (ContinuousMap.id _)) :
    zeroTheory.{0}.ClassicalQuillenFormalGroup μ where
  toFunctor := (Functor.const _).obj (AddCommGrpCat.of PUnit)
  iso := NatIso.ofComponents (fun B => Equiv.toIso
    { toFun := fun _ => zeroTheoryPoint _ _ B
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun φ => (zeroTheoryPoint_eq _ _ B φ).symm })
    (fun _ => by ext; exact (zeroTheoryPoint_eq _ _ _ _).trans (zeroTheoryPoint_eq _ _ _ _).symm)
  add_eq B _ _ :=
    haveI := subsingleton_zeroTheory_alg B
    ⟨zeroTheoryPoint _ _ B, RingHom.ext fun _ => Subsingleton.elim _ _,
      RingHom.ext fun _ => Subsingleton.elim _ _, RingHom.ext fun _ => Subsingleton.elim _ _⟩
  unit_left := hl
  unit_right := hr

/-- Degenerate witness, no hypotheses left: the zero spectrum and the trivial group functor over
the Segre map `μ = segreMap`, unital up to homotopy (`segreMap_unit_left`, `segreMap_unit_right`).
-/
def zeroQuillenSegre : zeroTheory.{0}.ClassicalQuillenFormalGroup segreMap.{0} :=
  zeroTheoryQuillen segreMap segreMap_unit_left segreMap_unit_right

/-- An `E∞` operad pair. -/
abbrev pair : Operad.EInfinityPair.{0} := ComplementaryLemmas.treePair

/-- The binary operation `(0, 1)` (addresses `[0]`, `[1]`) of the multiplicative operad. -/
def mulTwo : pair.mul.ops 2 :=
  ComplementaryLemmas.StepMap.const ⟨fun i => FreeMonoid.of (i : ℕ), fun i i' h hp => h (Fin.ext (by
    simpa [FreeMonoid.toList_of] using hp))⟩

/-- The zero ring as a discrete `E∞` ring space over `pair`. -/
abbrev zeroRing : EInfinityRingSpace pair :=
  EInfinityRingSpace.ofCommRing pair PUnit

/-- The one-point infinite loop sequence. -/
abbrev zeroSeq : InfiniteLoopSequence.{0} where
  space _ := PUnit
  base _ := PUnit.unit
  toLoop _ := @Homeomorph.homeomorphOfUnique _ _ _ _ _
    ⟨⟨⟨⟨fun _ => PUnit.unit, continuous_const⟩, rfl, rfl⟩⟩, fun _ => Path.ext rfl⟩
  toLoop_base _ := Path.ext rfl

open scoped Topology

/-- Equal maps are homotopic. -/
theorem homotopic_of_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : f.Homotopic g := by
  subst h; exact .refl f

/-- Two maps into a subsingleton space are homotopic. -/
theorem homotopic_of_subsingleton {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Subsingleton Y] (f g : C(X, Y)) : f.Homotopic g :=
  homotopic_of_eq (ContinuousMap.ext fun _ => Subsingleton.elim _ _)

/-- The zero module over `zeroRing`. -/
abbrev zeroModule : zeroRing.RingSpaceHomotopyModule where
  seq := zeroSeq
  act _ := ContinuousMap.const _ PUnit.unit
  act_base _ _ := rfl
  toLoop_act _ _ _ _ := rfl
  act_one _ := homotopic_of_subsingleton _ _
  act_zero _ := homotopic_of_subsingleton _ _
  act_mul _ _ := homotopic_of_subsingleton _ _
  act_add _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl))

/-- Every homotopy group of a subsingleton space is trivial. -/
theorem homotopyGroup_subsingleton {Z : Type} [TopologicalSpace Z] [Subsingleton Z] (n : ℕ)
    (z : Z) : Subsingleton (π_ n Z z) :=
  ⟨fun a b => Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) z)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) z) a b fun _ _ =>
      congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- A map between non-empty subsingleton spaces is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_of_subsingleton {Z Z' : Type} [TopologicalSpace Z]
    [TopologicalSpace Z'] [Subsingleton Z] [Nonempty Z] [Subsingleton Z'] (f : C(Z, Z')) :
    f.IsWeakHomotopyEquiv := by
  refine ⟨⟨fun a b _ => ?_, fun a => ⟨.mk (Classical.arbitrary Z), ?_⟩⟩, fun n z => ?_⟩
  · induction a
    induction b
    exact congrArg _ (Subsingleton.elim _ _)
  · induction a
    exact congrArg ZerothHomotopy.mk (Subsingleton.elim (α := Z') _ _)
  have := homotopyGroup_subsingleton n z
  have := homotopyGroup_subsingleton n (f z)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨Quotient.mk _ GenLoop.const,
    Subsingleton.elim _ _⟩⟩

/-- Degenerate witness: `C_*(X; 0) = 0` for the zero ring `A = 0` over `pair`, the constant
functor at the zero module; the coalgebra is defined whenever a flat structure exists, and is then
the zero flat coalgebra over `π₀0 = 0`. -/
def zeroChains : zeroRing.HomologyCoalgebraFunctor where
  chains := (Functor.const _).obj zeroModule
  map_weakEquiv _ _ _ := isWeakHomotopyEquiv_of_subsingleton (Z := PUnit) (Z' := PUnit) _
  unit := ⟨ContinuousMap.const _ PUnit.unit, mulTwo,
    haveI : Subsingleton zeroRing.carrier := inferInstanceAs (Subsingleton PUnit)
    haveI : Nonempty zeroRing.carrier := inferInstanceAs (Nonempty PUnit)
    isWeakHomotopyEquiv_of_subsingleton (Z' := PUnit) _, rfl,
    homotopic_of_subsingleton (Y := PUnit) _ _,
    fun _ => inferInstanceAs (Subsingleton (ZerothHomotopy PUnit))⟩
  empty _ := homotopyGroup_subsingleton (Z := PUnit) _ _
  additive _ _ n :=
    have h := homotopyGroup_subsingleton (Z := PUnit) (n.toNat + 2) PUnit.unit
    ⟨fun _ _ _ => Prod.ext (h.elim _ _) (h.elim _ _), fun _ => ⟨(1, 1), h.elim _ _⟩⟩
  sphere _ k :=
    have h := homotopyGroup_subsingleton (Z := PUnit) (k.toNat + 2) PUnit.unit
    have h' := homotopyGroup_subsingleton (Z := PUnit) ((k - _).toNat + 2) PUnit.unit
    ⟨⟨fun _ => 1, fun _ => ⟨1, h.elim _ _⟩, fun _ => Subtype.ext (h.elim _ _),
      fun _ => h'.elim _ _⟩⟩
  mayerVietoris _ _ _ _ _ _ n _ _ _ :=
    have h := homotopyGroup_subsingleton (Z := PUnit) (n.toNat + 2) PUnit.unit
    ⟨1, h.elim _ _, h.elim _ _⟩
  pi0Ring := CoalgebraSanity.pi0 pair PUnit
  coalg _ := ⟨∃ C : zeroRing.FlatCoalgebra, C.toModule = zeroModule,
    fun _ => CoalgebraSanity.zeroFlat pair PUnit⟩
  coalg_toModule _ _ := rfl
  coalg_pi0Ring _ _ := rfl
  coalg_flat _ C hC := ⟨C, hC⟩
  coalg_natural _ _ _ KX KY _ _ _ _ :=
    haveI : Subsingleton (CoalgebraSanity.pi0 pair PUnit).ring :=
      inferInstanceAs (Subsingleton PUnit)
    haveI := Module.subsingleton (CoalgebraSanity.pi0 pair PUnit).ring KY.obj
    haveI := Module.subsingleton (CoalgebraSanity.pi0 pair PUnit).ring
      (TensorProduct (CoalgebraSanity.pi0 pair PUnit).ring KY.obj KY.obj)
    have h := homotopyGroup_subsingleton (Z := PUnit) 2 PUnit.unit
    ⟨ObjectProperty.homMk ⟨CoalgHom.mk 0 (LinearMap.ext fun _ => Subsingleton.elim _ _)
        (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩,
      fun _ => h.elim _ _⟩
  counit_point _ := by
    have hR : Subsingleton (CoalgebraSanity.pi0 pair PUnit).ring :=
      inferInstanceAs (Subsingleton PUnit)
    have hC : Subsingleton (CoalgebraSanity.zeroCoalg (CoalgebraSanity.pi0 pair PUnit).ring) :=
      inferInstanceAs (Subsingleton PUnit)
    exact ⟨fun _ _ _ => @Subsingleton.elim _ hC _ _, fun _ => ⟨0, @Subsingleton.elim _ hR _ _⟩⟩

end QuillenFormalGroupSanity
