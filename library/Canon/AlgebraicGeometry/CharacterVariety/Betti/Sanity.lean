import Canon.AlgebraicGeometry.CharacterVariety.Betti
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

universe u

open CategoryTheory

open scoped commutatorElement

namespace AlgebraicGeometry.Space

variable {k : CommRingCat.{u}} (G : CommAlgCat.{u} k ⥤ GrpCat.{u})

/-- Any two `k`-algebra maps out of `k` agree. -/
lemma hom_from_base_eq {A : CommAlgCat.{u} k} (a b : CommAlgCat.of k k ⟶ A) : a = b :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (a.hom.commutes x).trans (b.hom.commutes x).symm)

/-- `Spec k` represents `Hom(1, G)`: the representation scheme of the trivial group. -/
def punitCorep : (representations PUnit.{u + 1} G).CorepresentableBy (CommAlgCat.of k k) where
  homEquiv {A} :=
    { toFun := fun _ => (1 : PUnit.{u + 1} →* G.obj A)
      invFun := fun _ => CommAlgCat.ofHom (Algebra.ofId k A)
      left_inv := fun _ => hom_from_base_eq _ _
      right_inv := fun ρ => MonoidHom.ext fun _ =>
        (map_one (show PUnit.{u + 1} →* G.obj A from ρ)).symm }
  homEquiv_comp g _ := MonoidHom.ext fun _ => (map_one (G.map g).hom).symm

/-- The representation variety of the trivial group (the disc) is a point.
Catalogue: rt-def-representation-variety. -/
theorem representations_punit_subsingleton (A : CommAlgCat.{u} k) :
    Subsingleton ((representations PUnit.{u + 1} G).obj A) :=
  ⟨fun (ρ σ : PUnit.{u + 1} →* G.obj A) => MonoidHom.ext fun _ =>
    (map_one ρ).trans (map_one σ).symm⟩

/-- `Hom(ℤ, G(A)) = G(A)`: a representation of `ℤ` is the image of the generator.
Catalogue: rt-con-representation-variety. -/
theorem representations_int_bijective {K : CommRingCat.{0}} (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    (A : CommAlgCat.{0} K) :
    Function.Bijective fun ρ : (representations (Multiplicative ℤ) G).obj A =>
      (show Multiplicative ℤ →* G.obj A from ρ) (.ofAdd 1) :=
  (zpowersHom (G.obj A)).symm.bijective

/-- `Hom(F₂, G(A)) = G(A) × G(A)`: a representation of the free group on two generators is
determined by the pair of images of the generators, and every pair arises; that is, the map
`ρ ↦ (ρ (of 0), ρ (of 1))` is bijective (a non-abelian `Γ`).
Catalogue: rt-def-representation-variety. -/
theorem representations_freeGroup_two_bijective {K : CommRingCat.{0}}
    (G : CommAlgCat.{0} K ⥤ GrpCat.{0}) (A : CommAlgCat.{0} K) :
    Function.Bijective fun ρ : (representations (FreeGroup (Fin 2)) G).obj A =>
      ((show FreeGroup (Fin 2) →* G.obj A from ρ) (.of 0),
        (show FreeGroup (Fin 2) →* G.obj A from ρ) (.of 1)) :=
  (FreeGroup.lift.symm.trans (piFinTwoEquiv fun _ => G.obj A)).bijective

/-- `GL_0(A)` is the trivial group (dimension zero).
Catalogue: rt-con-representation-variety-scheme-hom. -/
theorem generalLinear_zero_subsingleton (A : CommAlgCat.{u} k) :
    Subsingleton ((generalLinear 0).obj A) :=
  ⟨fun (_ _ : Matrix.GeneralLinearGroup (Fin 0) A) => Units.ext (Subsingleton.elim _ _)⟩

/-- `R(Γ, 0)` is a point for every `Γ`: the only rank-zero representation is trivial.
Catalogue: rt-con-representation-variety-scheme-hom. -/
theorem representations_generalLinear_zero (Γ : Type u) [Group Γ] (A : CommAlgCat.{u} k) :
    Subsingleton ((representations Γ (generalLinear 0)).obj A) :=
  ⟨fun (_ _ : Γ →* Matrix.GeneralLinearGroup (Fin 0) A) => MonoidHom.ext fun _ =>
    Units.ext (Subsingleton.elim _ _)⟩

/-- `GL_1(A) = Aˣ`: at rank one the determinant is an isomorphism.
Catalogue: rt-con-representation-variety-scheme-hom. -/
theorem generalLinear_one_det_bijective (A : CommAlgCat.{u} k) :
    Function.Bijective fun g : (generalLinear 1).obj A =>
      Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin 1) A from g) := by
  refine ⟨fun g h hgh => ?_, fun u => ⟨Units.map (Matrix.scalar (Fin 1) : A →+* _).toMonoidHom u,
    Units.ext ?_⟩⟩
  · refine Units.ext (Matrix.ext fun i j => ?_)
    have := congrArg Units.val hgh
    change Matrix.det (show Matrix.GeneralLinearGroup (Fin 1) A from g).1 =
      Matrix.det (show Matrix.GeneralLinearGroup (Fin 1) A from h).1 at this
    rw [Matrix.det_fin_one, Matrix.det_fin_one] at this
    rwa [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  · simp

/-- The determinant `GL_n → 𝔾_m` is natural in `A` (so at `n = 1` it is a natural isomorphism
`GL_1 ≅ 𝔾_m`). Catalogue: rt-con-representation-variety-scheme-hom. -/
theorem generalLinear_det_map {n : ℕ} {A B : CommAlgCat.{u} k} (f : A ⟶ B)
    (g : (generalLinear n).obj A) :
    Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin n) B from
      (generalLinear n).map f g) =
      Units.map f.hom.toMonoidHom
        (Matrix.GeneralLinearGroup.det (show Matrix.GeneralLinearGroup (Fin n) A from g)) :=
  Matrix.GeneralLinearGroup.map_det _ _

/-- `g` fixes `ρ` under conjugation iff `g` commutes with the image of `ρ`.
Catalogue: rt-con-representation-variety. -/
theorem conjAction_smul_eq_self_iff (Γ : Type u) [Group Γ] (A : CommAlgCat.{u} k)
    (g : G.obj A) (ρ : Γ →* G.obj A) :
    (show Γ →* G.obj A from (conjAction Γ G).smul A g ρ) = ρ ↔ ∀ γ, Commute g (ρ γ) := by
  constructor
  · intro h γ
    exact mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun h γ)
  · intro h
    exact MonoidHom.ext fun γ => mul_inv_eq_of_eq_mul (h γ).eq

/-- For the trivial group every function is invariant: `M_B = Spec k` is a point.
Catalogue: rt-def-betti-moduli-space-representations. -/
theorem conjInvariants_punit : conjInvariants (punitCorep G) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro A g φ
  exact congrArg (fun χ : CommAlgCat.of k k ⟶ A => χ.hom f) (hom_from_base_eq _ _)

/-- `M_B(pt) ≅ Spec k`: the Betti moduli space of the trivial group is a point.
Catalogue: rt-def-betti-moduli-space-representations. -/
theorem characterVariety_punit :
    Nonempty (characterVariety (punitCorep G) ≅ Spec (.of k)) :=
  ⟨(Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso
    ((Subalgebra.equivOfEq _ _ (conjInvariants_punit G)).trans
      Subalgebra.topEquiv).toRingEquiv).op).symm⟩

/-- Invariant functions take equal values at points with conjugate representations.
Catalogue: rt-con-betti-moduli-space. -/
theorem conjInvariants_apply_eq_of_conj {Γ : Type u} [Group Γ] {R : CommAlgCat.{u} k}
    (e : (representations Γ G).CorepresentableBy R) {f : R} (hf : f ∈ conjInvariants e)
    {A : CommAlgCat.{u} k} (φ ψ : R ⟶ A) (g : G.obj A)
    (h : ∀ γ, g * (show Γ →* G.obj A from e.homEquiv φ) γ * g⁻¹ =
      (show Γ →* G.obj A from e.homEquiv ψ) γ) :
    φ f = ψ f := by
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer] at hf
  have hconj : (conjAction Γ G).smul A g (e.homEquiv φ) = e.homEquiv ψ := MonoidHom.ext h
  have := hf A g φ
  rwa [hconj, Equiv.symm_apply_apply] at this

/-- For commutative `G` conjugation is trivial, so every function on `Hom(Γ, G)` is invariant:
`M_B = Hom(Γ, G)`. Catalogue: rt-con-betti-moduli-space. -/
theorem conjInvariants_eq_top_of_commute {Γ : Type u} [Group Γ] {R : CommAlgCat.{u} k}
    (e : (representations Γ G).CorepresentableBy R)
    (hG : ∀ (A : CommAlgCat.{u} k) (a b : G.obj A), Commute a b) :
    conjInvariants e = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro A g φ
  have : (conjAction Γ G).smul A g (e.homEquiv φ) = e.homEquiv φ :=
    MonoidHom.ext fun γ => mul_inv_eq_of_eq_mul (hG A g _).eq
  rw [this, Equiv.symm_apply_apply]

/-- The quotient map `Spec R → M_B` identifies points with conjugate representations.
Catalogue: rt-def-betti-moduli-space-representations. -/
theorem characterVariety_map_eq_of_conj {Γ : Type u} [Group Γ] {R : CommAlgCat.{u} k}
    (e : (representations Γ G).CorepresentableBy R) {A : CommAlgCat.{u} k} (φ ψ : R ⟶ A)
    (g : G.obj A)
    (h : ∀ γ, g * (show Γ →* G.obj A from e.homEquiv φ) γ * g⁻¹ =
      (show Γ →* G.obj A from e.homEquiv ψ) γ) :
    (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (conjInvariants e).val.toRingHom) :
      Spec (.of A) ⟶ characterVariety e) =
      Spec.map (CommRingCat.ofHom ψ.hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (conjInvariants e).val.toRingHom) := by
  rw [← Spec.map_comp]
  refine (Spec.map_comp _ _).symm.trans ?_
  congr 1
  ext r
  exact conjInvariants_apply_eq_of_conj G e r.2 φ ψ g h

/-- Genus zero (the sphere): `Rep_G` is a point.
Catalogue: rt-def-representation-variety-2. -/
theorem surfaceRepresentations_zero_subsingleton (A : CommAlgCat.{u} k) :
    Subsingleton ((surfaceRepresentations G 0).obj A) :=
  ⟨fun (_ _ : {x : Fin 0 → G.obj A × G.obj A //
      (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod = 1}) =>
    Subtype.ext (funext fun i => i.elim0)⟩

/-- Genus one (the torus): `Rep_G` is the variety of commuting pairs.
Catalogue: rt-con-character-variety-representation-variety-surface-group. -/
theorem surfaceRepresentations_one_equiv (A : CommAlgCat.{u} k) :
    Nonempty ((surfaceRepresentations G 1).obj A ≃
      {p : G.obj A × G.obj A // Commute p.1 p.2}) :=
  ⟨{ toFun := fun (x : {x : Fin 1 → G.obj A × G.obj A //
          (List.ofFn fun i => ⁅(x i).1, (x i).2⁆).prod = 1}) =>
        ⟨x.1 0, by simpa [List.ofFn_succ, commutatorElement_eq_one_iff_commute] using x.2⟩
     invFun := fun p => ⟨fun _ => p.1, by
       simpa [List.ofFn_succ, commutatorElement_eq_one_iff_commute] using p.2⟩
     left_inv := fun x => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i])
     right_inv := fun _ => rfl }⟩

/-- Genus one: a pair `(a, b)` is a point of `Rep_G` iff `a` and `b` commute.
Catalogue: rt-con-character-variety-representation-variety-surface-group. -/
theorem surfaceRepresentations_one_exists_iff (A : CommAlgCat.{u} k) (a b : G.obj A) :
    (∃ x : (surfaceRepresentations G 1).obj A,
      (show Fin 1 → G.obj A × G.obj A from x.1) 0 = (a, b)) ↔ Commute a b := by
  constructor
  · rintro ⟨⟨x, h⟩, hx⟩
    change x 0 = (a, b) at hx
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at h
    rw [hx] at h
    exact (commutatorElement_eq_one_iff_commute).1 h
  · intro h
    exact ⟨⟨fun _ => (a, b), by simpa [List.ofFn_succ, commutatorElement_eq_one_iff_commute]⟩,
      rfl⟩

/-- `R_B(X, x, 0)` is a point (rank zero).
Catalogue: rt-def-betti-representation-space-r-b. -/
theorem bettiRepresentationSpace_generalLinear_zero (X : Over (Spec (.of ℂ)))
    (x : ComplexPoints X) (A : CommAlgCat.{0} (CommRingCat.of ℂ)) :
    Subsingleton ((bettiRepresentationSpace X x (generalLinear 0)).obj A) :=
  representations_generalLinear_zero _ A

/-- Evaluation at a loop class `[δ] ∈ π₁(X^an, x)` is natural: `R_B(X, x, G)(A) → G(A)`,
`ρ ↦ ρ([δ])`. Catalogue: rt-def-betti-representation-space-r-b. -/
theorem bettiRepresentationSpace_map_apply (X : Over (Spec (.of ℂ))) (x : ComplexPoints X)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) {A B : CommAlgCat.{0} (CommRingCat.of ℂ)}
    (f : A ⟶ B) (ρ : (bettiRepresentationSpace X x G).obj A)
    (δ : FundamentalGroup (ComplexPoints X) x) :
    (show FundamentalGroup (ComplexPoints X) x →* G.obj B from
      (bettiRepresentationSpace X x G).map f ρ) δ =
      G.map f ((show FundamentalGroup (ComplexPoints X) x →* G.obj A from ρ) δ) :=
  rfl

/-- A path `p : x ⇝ y` in `X^an` identifies `R_B(X, x, G)` with `R_B(X, y, G)` by precomposition
with the change of base point `π₁(X^an, y) ≅ π₁(X^an, x)`.
Catalogue: rt-def-betti-representation-space-r-b. -/
theorem bettiRepresentationSpace_basepoint_bijective (X : Over (Spec (.of ℂ)))
    {x y : ComplexPoints X} (p : Path x y)
    (G : CommAlgCat.{0} (CommRingCat.of ℂ) ⥤ GrpCat.{0}) (A : CommAlgCat.{0} (CommRingCat.of ℂ)) :
    Function.Bijective fun ρ : (bettiRepresentationSpace X x G).obj A =>
      (((show FundamentalGroup (ComplexPoints X) x →* G.obj A from ρ).comp
        (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.toMonoidHom :
          FundamentalGroup (ComplexPoints X) y →* G.obj A) :
        (bettiRepresentationSpace X y G).obj A) := by
  set e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  refine ⟨fun ρ σ h => MonoidHom.ext fun δ => ?_, fun σ => ⟨(show FundamentalGroup
    (ComplexPoints X) y →* G.obj A from σ).comp e.toMonoidHom, MonoidHom.ext fun δ => ?_⟩⟩
  · have := DFunLike.congr_fun h (e δ)
    change (show FundamentalGroup (ComplexPoints X) x →* G.obj A from ρ) (e.symm (e δ)) =
      (show FundamentalGroup (ComplexPoints X) x →* G.obj A from σ) (e.symm (e δ)) at this
    rwa [MulEquiv.symm_apply_apply] at this
  · simp

/-- The inversion automorphism of `ℤ` acts on `Hom(ℤ, G) = G` by `g ↦ g⁻¹`.
Catalogue: rt-def-betti-representation-space-r-b-hom. -/
theorem precompAction_inv {K : CommRingCat.{0}} (G : CommAlgCat.{0} K ⥤ GrpCat.{0})
    (A : CommAlgCat.{0} K)
    (ρ : Multiplicative ℤ →* G.obj A) :
    (show Multiplicative ℤ →* G.obj A from (precompAction (Multiplicative ℤ) G
      (MonoidHom.id _)).smul A (MulEquiv.inv (Multiplicative ℤ)) ρ) (.ofAdd 1) =
      (ρ (.ofAdd 1))⁻¹ := by
  change ρ ((MulEquiv.inv (Multiplicative ℤ)).symm (.ofAdd 1)) = _
  simp

/-- The product family `S × F → S` with section `s ↦ (s, y)` has trivial monodromy: `π₁(S, t)`
acts trivially on `π₁(F, y)`. Catalogue: rt-def-relative-betti-representation-space-r-b. -/
theorem RelativeBettiRepresentationSpace.lift_eq_one_of_prod (S F : TopCat.{u}) (y : F) (t : S)
    (M : RelativeBettiRepresentationSpace (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
      TopCat.of (S × F) ⟶ S) (TopCat.ofHom ⟨fun s => (s, y), by fun_prop⟩) (fun _ => rfl) t) :
    M.lift = 1 := by
  ext γ' δ
  obtain ⟨γ, rfl⟩ : ∃ γ : Path t t, FundamentalGroup.fromPath (.mk γ) = γ' :=
    Quotient.exists_rep (FundamentalGroup.toPath γ')
  obtain ⟨Φ, h, hx, hf, h0, hh, hsec, hlift⟩ := M.isTransport γ
  rw [hlift, MonoidHom.one_apply, MulAut.one_apply]
  set x₀ := (⟨(TopCat.ofHom ⟨fun s => (s, y), by fun_prop⟩ : S ⟶ TopCat.of (S × F)) t, rfl⟩ :
    {z : TopCat.of (S × F) // (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ :
      TopCat.of (S × F) ⟶ S) z = t})
  set p : Path (h x₀) x₀ := (Path.refl x₀).cast hx rfl
  let K : ContinuousMap.Homotopy h (ContinuousMap.id _) :=
    { toFun := fun q => ⟨(t, (Φ (unitInterval.symm q.1, q.2)).2), rfl⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact (h z).2.symm
        · simp only [unitInterval.symm_zero]
          exact congrArg Prod.snd (hh z).symm
      map_one_left := fun z => by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · exact z.2.symm
        · simp only [unitInterval.symm_one]
          exact congrArg Prod.snd (h0 z) }
  have hK : K.evalAt x₀ = p := by
    refine Path.ext (funext fun s => Subtype.ext (Prod.ext rfl ?_))
    change (Φ (unitInterval.symm s, x₀)).2 = y
    rw [hsec]
    rfl
  have key : ∀ q : Path x₀ x₀, ((q.map h.continuous).trans p).Homotopic (p.trans q) := by
    intro q
    have := Path.Homotopic.map_trans_evalAt K q
    rw [hK] at this
    simpa using this
  have hc : ∀ d : Path.Homotopic.Quotient x₀ x₀,
      (d.map h).trans (.mk p) = (Path.Homotopic.Quotient.mk p).trans d := by
    intro d
    rcases Path.Homotopic.Quotient.mk_surjective d with ⟨q, rfl⟩
    exact Path.Homotopic.Quotient.eq.2 (key q)
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath, Iso.conj_apply, Iso.inv_comp_eq]
  exact hc _

/-- In rank `n`, `[γ]` acts on `R(π₁(X_t, ξ(t)), n)` by `ρ ↦ ρ ∘ M.lift([γ]⁻¹)`.
Catalogue: rt-def-relative-betti-representation-space-r-b. -/
theorem RelativeBettiRepresentationSpace.action_smul {E S : TopCat.{u}} {f : E ⟶ S}
    {ξ : S ⟶ E} {hξ : ∀ s, f (ξ s) = s} {t : S} (M : RelativeBettiRepresentationSpace f ξ hξ t)
    (n : ℕ) (A : CommAlgCat.{u} k) (γ : FundamentalGroup S t)
    (ρ : FundamentalGroup {z : E // f z = t} ⟨ξ t, hξ t⟩ →* (generalLinear n).obj A) :
    (show FundamentalGroup {z : E // f z = t} ⟨ξ t, hξ t⟩ →* (generalLinear n).obj A from
      (M.action (generalLinear n)).smul A γ ρ) = ρ.comp (M.lift γ⁻¹).toMonoidHom := by
  ext δ
  rw [map_inv]
  rfl

/-- Where the outer monodromy is trivial (e.g. `S` a point) `π₁(S)` acts trivially: the relative
space is the absolute `M_B(X_t)`. Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
theorem RelativeBettiModuliSpace.action_eq_one {E S : TopCat.{u}} {f : E ⟶ S} {t : S}
    {x : {z : E // f z = t}} {R : CommAlgCat.{u} k}
    {e : (representations (FundamentalGroup {z : E // f z = t} x) G).CorepresentableBy R}
    (M : RelativeBettiModuliSpace f t x e) (γ : FundamentalGroup S t)
    (hγ : M.monodromy.toHom γ = 1) : M.action γ = 1 := by
  refine AlgEquiv.ext fun h => Subtype.ext ?_
  have h₁ := M.action_spec γ 1 (by simp [hγ]) h R (𝟙 R)
  have h₂ : (e.homEquiv (𝟙 R)).comp (1 : MulAut (FundamentalGroup {z : E // f z = t} x)).toMonoidHom
      = e.homEquiv (𝟙 R) := MonoidHom.ext fun _ => rfl
  rw [h₂, Equiv.symm_apply_apply] at h₁
  simpa using h₁

/-- The action is determined by the outer monodromy: two relative moduli spaces with the same
monodromy have the same action. Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
theorem RelativeBettiModuliSpace.action_ext {E S : TopCat.{u}} {f : E ⟶ S} {t : S}
    {x : {z : E // f z = t}} {R : CommAlgCat.{u} k}
    {e : (representations (FundamentalGroup {z : E // f z = t} x) G).CorepresentableBy R}
    (M M' : RelativeBettiModuliSpace f t x e) (h : M.monodromy.toHom = M'.monodromy.toHom) :
    M.action = M'.action := by
  ext γ r
  obtain ⟨ψ, hψ⟩ := QuotientGroup.mk_surjective (M.monodromy.toHom γ)
  have h₁ := M.action_spec γ ψ hψ r R (𝟙 R)
  have h₂ := M'.action_spec γ ψ (hψ.trans (DFunLike.congr_fun h γ)) r R (𝟙 R)
  exact h₁.trans h₂.symm

/-- For the trivial group (the disc) every `g ∈ G(A)` is an automorphism of the point over `A`:
`Ch_G = pt/G`. Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
theorem characterStack_punit_aut (A : CommAlgCat.{u} k) (g : G.obj A) :
    ∃ m : CharacterStack.Hom (⟨A, 1⟩ : CharacterStack PUnit.{u + 1} G) ⟨A, 1⟩,
      m.base = 𝟙 A ∧ m.conj = g :=
  ⟨⟨𝟙 A, g, fun _ => by simp⟩, rfl, rfl⟩

/-- Over a fixed `A`, two representations are isomorphic in the character stack iff conjugate.
Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
theorem characterStack_hom_iff (Γ : Type u) [Group Γ] (A : CommAlgCat.{u} k)
    (ρ σ : Γ →* G.obj A) :
    (∃ m : CharacterStack.Hom (⟨A, ρ⟩ : CharacterStack Γ G) ⟨A, σ⟩, m.base = 𝟙 A) ↔
      ∃ g : G.obj A, ∀ γ, g * ρ γ * g⁻¹ = σ γ := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m.conj, fun γ => mul_inv_eq_of_eq_mul ?_⟩
    have := m.conj_spec γ
    rw [hm] at this
    simpa using this
  · rintro ⟨g, hg⟩
    exact ⟨⟨𝟙 A, g, fun γ => by simp [← hg γ]⟩, rfl⟩

/-- The fibres of `Ch_G(Γ) → CommAlgCat k` are groupoids: a morphism over an identity is an
isomorphism. Catalogue: rt-def-character-stack-betti-local-systems-stack. -/
theorem CharacterStack.isIso_of_proj_map_eq_id (Γ : Type u) [Group Γ] {A : CommAlgCat.{u} k}
    {ρ σ : Γ →* G.obj A} (m : (⟨A, ρ⟩ : CharacterStack Γ G) ⟶ ⟨A, σ⟩)
    (hm : (CharacterStack.proj Γ G).map m = 𝟙 A) : IsIso m := by
  have hb : m.base = 𝟙 A := hm
  have hc : ∀ γ, m.conj * ρ γ = σ γ * m.conj := fun γ => by
    simpa [hb] using m.conj_spec γ
  refine ⟨⟨⟨𝟙 A, m.conj⁻¹, fun γ => ?_⟩, ?_, ?_⟩⟩
  · simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hc, mul_inv_cancel_right]
  · refine CharacterStack.Hom.ext ?_ ?_
    · change m.base ≫ 𝟙 A = 𝟙 A
      rw [hb, Category.comp_id]
    · change m.conj⁻¹ * G.map (𝟙 A) m.conj = 1
      simp
  · refine CharacterStack.Hom.ext ?_ ?_
    · change 𝟙 A ≫ m.base = 𝟙 A
      rw [hb, Category.comp_id]
    · change m.conj * G.map m.base m.conj⁻¹ = 1
      simp [hb]

noncomputable section

open ComplexConjugate

/-- The Klein bottle `K = {(s, a, b) ∈ S¹ × ℝ × ℂ | a² + |b|² = 1, b = s b̄}`, a circle bundle
over `S¹`: the fibre over `s` is the great circle of `S² ⊆ ℝ × ℂ` in the direction `√s`. -/
abbrev KleinBottle : Type :=
  {p : Circle × ℝ × ℂ // p.2.1 ^ 2 + Complex.normSq p.2.2 = 1 ∧ p.2.2 = p.1 * conj p.2.2}

/-- The rotation `c · (s, a, b) = (c² s, a, c b)` of `K` by `c ∈ S¹`. -/
def kleinRotate (c : Circle) (p : KleinBottle) : KleinBottle :=
  ⟨(c * c * p.1.1, p.1.2.1, c * p.1.2.2), by
    obtain ⟨⟨s, a, b⟩, h₁, h₂⟩ := p
    refine ⟨by simpa [Complex.normSq_mul] using h₁, ?_⟩
    simp only [Circle.coe_mul, map_mul] at h₂ ⊢
    have hc : (c : ℂ) * conj (c : ℂ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    calc (c : ℂ) * b = c * (s * conj b) := by rw [← h₂]
      _ = c * c * s * (conj (c : ℂ) * conj b) := by
        linear_combination (-(c : ℂ) * s * conj b) * hc⟩

/-- The base coordinate of `c · p` is `c² s`. -/
@[simp] theorem kleinRotate_fst (c : Circle) (p : KleinBottle) :
    (kleinRotate c p).1.1 = c * c * p.1.1 := rfl

/-- Rotation fixes the coordinate `a`. -/
@[simp] theorem kleinRotate_a (c : Circle) (p : KleinBottle) :
    (kleinRotate c p).1.2.1 = p.1.2.1 := rfl

/-- Rotation multiplies the coordinate `b` by `c`. -/
@[simp] theorem kleinRotate_b (c : Circle) (p : KleinBottle) :
    (kleinRotate c p).1.2.2 = c * p.1.2.2 := rfl

/-- The rotation action `S¹ × K → K` is continuous. -/
theorem continuous_kleinRotate : Continuous fun q : Circle × KleinBottle => kleinRotate q.1 q.2 :=
  by unfold kleinRotate; fun_prop

/-- The projection `K → S¹`, `(s, a, b) ↦ s`. -/
def kleinProj : TopCat.of KleinBottle ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun p => p.1.1, by fun_prop⟩

/-- The section `s ↦ (s, 1, 0)` through the pole of each fibre. -/
def kleinSection : TopCat.of Circle ⟶ TopCat.of KleinBottle :=
  TopCat.ofHom ⟨fun s => ⟨(s, 1, 0), by simp⟩, by fun_prop⟩

/-- The fibre `K_1` over `1 ∈ S¹`: the circle `a² + b² = 1`, `b` real. -/
abbrev KleinFiber : Type := {z : TopCat.of KleinBottle // kleinProj z = (1 : Circle)}

/-- The base point `ξ(1) = (1, 1, 0)` of the fibre. -/
def kleinPole : KleinFiber := ⟨kleinSection 1, rfl⟩

/-- The reflection `(1, a, b) ↦ (1, a, -b)` of the fibre (rotation by `-1`). -/
def kleinReflect : C(KleinFiber, KleinFiber) where
  toFun z := ⟨kleinRotate (-1) z.1, by
    change (-1 : Circle) * (-1) * z.1.1.1 = 1
    have := z.2
    simp only [neg_mul, one_mul, neg_neg]
    exact this⟩
  continuous_toFun := by
    have := continuous_kleinRotate.comp (continuous_const.prodMk continuous_subtype_val
      (f := fun _ : KleinFiber => (-1 : Circle)))
    exact this.subtype_mk _

/-- The reflection fixes the pole. -/
theorem kleinReflect_pole : kleinReflect kleinPole = kleinPole :=
  Subtype.ext (Subtype.ext (Prod.ext (by simp [kleinReflect, kleinPole, kleinSection])
    (Prod.ext rfl (by simp [kleinReflect, kleinPole, kleinSection]))))

/-- The reflection is an involution. -/
theorem kleinReflect_kleinReflect (z : KleinFiber) : kleinReflect (kleinReflect z) = z :=
  Subtype.ext (Subtype.ext (Prod.ext (by simp [kleinReflect, kleinRotate])
    (Prod.ext rfl (by simp [kleinReflect, kleinRotate]))))

/-- The map induced by the reflection on `π₁` is an involution. -/
theorem kleinReflect_mapOfEq_comp :
    (FundamentalGroup.mapOfEq kleinReflect kleinReflect_pole).comp
      (FundamentalGroup.mapOfEq kleinReflect kleinReflect_pole) = MonoidHom.id _ := by
  ext δ
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply, FundamentalGroup.mapOfEq_apply,
    MonoidHom.id_apply]
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg _ (Path.ext (funext fun t => kleinReflect_kleinReflect (q t)))

/-- The reflection `σ_*` on `π₁(K_1, ξ(1))`, an involution. -/
def kleinReflectAut : MulAut (FundamentalGroup KleinFiber kleinPole) :=
  MonoidHom.toMulEquiv (FundamentalGroup.mapOfEq kleinReflect kleinReflect_pole)
    (FundamentalGroup.mapOfEq kleinReflect kleinReflect_pole)
    kleinReflect_mapOfEq_comp kleinReflect_mapOfEq_comp

/-- `σ_*² = 1`. -/
theorem kleinReflectAut_mul_self : kleinReflectAut * kleinReflectAut = 1 :=
  MulEquiv.ext fun δ => DFunLike.congr_fun kleinReflect_mapOfEq_comp δ

/-- `σ_*ⁿ` is `1` for even `n` and `σ_*` for odd `n`. -/
theorem kleinReflectAut_zpow (n : ℤ) :
    kleinReflectAut ^ n = if Even n then 1 else kleinReflectAut := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [if_pos (even_two_mul k), zpow_mul, zpow_two, kleinReflectAut_mul_self, one_zpow]
  · rw [if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one k)), zpow_add_one, zpow_mul,
      zpow_two, kleinReflectAut_mul_self, one_zpow, one_mul]

/-- The deck group `2πℤ` is infinite. -/
instance : Infinite (AddSubgroup.zmultiples (2 * Real.pi)) :=
  Infinite.of_injective (fun k : ℤ => (⟨k • (2 * Real.pi), k, rfl⟩ :
    AddSubgroup.zmultiples (2 * Real.pi))) fun a b h => by
      have := congrArg Subtype.val h
      simpa [Real.pi_ne_zero] using this

/-- `2π` generates the deck group `2πℤ` of `exp : ℝ → S¹`. -/
theorem zmultiples_two_pi_eq_top :
    AddSubgroup.zmultiples (⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩ :
      AddSubgroup.zmultiples (2 * Real.pi)) = ⊤ :=
  eq_top_iff.2 fun ⟨_, k, hk⟩ _ => ⟨k, Subtype.ext hk⟩

/-- The winding number `π₁(S¹, 1) → ℤ`, read off the lift along `exp : ℝ → S¹`. -/
def circleWinding : FundamentalGroup Circle 1 →* Multiplicative ℤ :=
  (AddMonoidHom.toMultiplicative
    (intEquivOfZMultiplesEqTop _ zmultiples_two_pi_eq_top).symm.toAddMonoidHom).comp
    (MulOpposite.opMulEquiv.symm.toMonoidHom.comp
      (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite ⟨0, by simp⟩))

/-- The lift of a loop at `1` along `exp`, starting at `0`. -/
def circleLift (γ : Path (1 : Circle) 1) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ.toContinuousMap 0 (by simp)

/-- The lift of a loop ends at `2π` times its winding number. -/
theorem circleLift_one (γ : Path (1 : Circle) 1) :
    circleLift γ 1 =
      ((Multiplicative.toAdd (circleWinding (FundamentalGroup.fromPath (.mk γ))) : ℤ) : ℝ) *
        (2 * Real.pi) := by
  have h := Circle.isAddQuotientCoveringMap_exp.unop_fundamentalGroupToMulOpposite_smul
    (e := ⟨0, by simp⟩) (γ := FundamentalGroup.fromPath (.mk γ))
  change _ = circleLift γ 1 at h
  rw [← h]
  simp only [circleWinding, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulOpposite.coe_symm_opMulEquiv, AddMonoidHom.toMultiplicative_apply_apply,
    AddEquiv.coe_toAddMonoidHom, toAdd_ofAdd]
  generalize MulOpposite.unop _ = g
  obtain ⟨m, hm⟩ := (intEquivOfZMultiplesEqTop _ zmultiples_two_pi_eq_top).surjective
    (Multiplicative.toAdd g)
  rw [← hm, AddEquiv.symm_apply_apply]
  change ((Multiplicative.toAdd g : AddSubgroup.zmultiples (2 * Real.pi)) : ℝ) + 0 = _
  rw [← hm, add_zero, intEquivOfZMultiplesEqTop_apply]
  simp

/-- `√γ`: half the lifted angle. -/
def circleSqrt (γ : Path (1 : Circle) 1) : C(unitInterval, Circle) :=
  Circle.exp.comp ⟨fun τ => circleLift γ τ / 2, by fun_prop⟩

/-- `√γ(τ)² = γ(τ)`. -/
theorem circleSqrt_mul_self (γ : Path (1 : Circle) 1) (τ : unitInterval) :
    circleSqrt γ τ * circleSqrt γ τ = γ τ := by
  rw [circleSqrt, ContinuousMap.comp_apply, ← Circle.exp_add]
  simp only [ContinuousMap.coe_mk, add_halves]
  exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap 0 _) τ

/-- `√γ(0) = 1`. -/
theorem circleSqrt_zero (γ : Path (1 : Circle) 1) : circleSqrt γ 0 = 1 := by
  simp [circleSqrt, circleLift, IsCoveringMap.liftPath_zero]

/-- `exp(iπ) = -1` in `S¹`. -/
theorem circle_exp_pi : Circle.exp Real.pi = -1 :=
  Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- `√γ(1) = (-1)^{deg γ}`. -/
theorem circleSqrt_one (γ : Path (1 : Circle) 1) :
    circleSqrt γ 1 = if Even (Multiplicative.toAdd
      (circleWinding (FundamentalGroup.fromPath (.mk γ)))) then 1 else -1 := by
  have h : circleSqrt γ 1 = Circle.exp (((Multiplicative.toAdd
      (circleWinding (FundamentalGroup.fromPath (.mk γ))) : ℤ) : ℝ) * Real.pi) := by
    simp only [circleSqrt, ContinuousMap.comp_apply, ContinuousMap.coe_mk, circleLift_one]
    ring_nf
  rw [h]
  generalize Multiplicative.toAdd (circleWinding (FundamentalGroup.fromPath (.mk γ))) = n
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [if_pos (even_two_mul k)]
    convert Circle.exp_int_mul_two_pi k using 2
    push_cast; ring
  · rw [if_neg (Int.not_even_iff_odd.2 (odd_two_mul_add_one k))]
    rw [show (((2 * k + 1 : ℤ)) : ℝ) * Real.pi = k * (2 * Real.pi) + Real.pi by push_cast; ring,
      Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul, circle_exp_pi]

/-- Rotation by `1` is the identity. -/
theorem kleinRotate_one (p : KleinBottle) : kleinRotate 1 p = p :=
  Subtype.ext (Prod.ext (by simp) (Prod.ext rfl (by simp)))

/-- Transport along `γ`: rotate by `√γ`. -/
def kleinTransport (γ : Path (1 : Circle) 1) :
    C(unitInterval × KleinFiber, TopCat.of KleinBottle) :=
  ⟨fun q => kleinRotate (circleSqrt γ q.1) q.2.1,
    continuous_kleinRotate.comp (((circleSqrt γ).continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))⟩

/-- The end map of the transport. -/
def kleinEnd (γ : Path (1 : Circle) 1) : C(KleinFiber, KleinFiber) :=
  ⟨fun z => ⟨kleinTransport γ (1, z), by
    change circleSqrt γ 1 * circleSqrt γ 1 * z.1.1.1 = 1
    rw [circleSqrt_mul_self, γ.target, one_mul]; exact z.2⟩,
    ((kleinTransport γ).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

/-- The end map of the transport is the identity for even degree, the reflection for odd. -/
theorem kleinEnd_eq (γ : Path (1 : Circle) 1) :
    kleinEnd γ = if Even (Multiplicative.toAdd
      (circleWinding (FundamentalGroup.fromPath (.mk γ)))) then ContinuousMap.id _
      else kleinReflect := by
  ext1 z
  refine Subtype.ext ?_
  change kleinRotate (circleSqrt γ 1) z.1 = _
  rw [circleSqrt_one]
  split_ifs
  · exact kleinRotate_one _
  · rfl

/-- Conjugating by a constant path is conjugating by `eqToIso`. -/
theorem conj_refl_cast {X : Type*} [TopologicalSpace X] {x y : X} (hy : y = x)
    (d : FundamentalGroup X y) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath ((Path.refl x).cast hy rfl) d =
      (eqToIso (congrArg FundamentalGroupoid.mk hy)).conj d := by
  subst hy
  have h1 : (Groupoid.isoEquivHom (FundamentalGroupoid.mk y) (FundamentalGroupoid.mk y)).symm
      (Path.Homotopic.Quotient.mk ((Path.refl y).cast rfl rfl)) = Iso.refl _ := by
    ext; rfl
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath]
  exact (congrArg (fun i => Iso.conj i d) h1).trans rfl

/-- `mapOfEq` depends only on the map. -/
theorem mapOfEq_congr {X : Type*} [TopologicalSpace X] {x : X} {h₁ h₂ : C(X, X)}
    (h : h₁ = h₂) (hx₁ : h₁ x = x) (hx₂ : h₂ x = x) (δ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq h₁ hx₁ δ = FundamentalGroup.mapOfEq h₂ hx₂ δ := by
  subst h; rfl

/-- The identity map induces the identity on `π₁`. -/
theorem mapOfEq_id {X : Type*} [TopologicalSpace X] {x : X} (δ : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) rfl δ = δ := by
  induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
  rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_cast]
  rfl

/-- The monodromy of the Klein bottle: `[γ] ↦ σ_*^{deg γ}`. -/
def kleinLift : FundamentalGroup Circle 1 →* MulAut (FundamentalGroup KleinFiber kleinPole) :=
  (zpowersHom _ kleinReflectAut).comp circleWinding

/-- The transport lies over `γ`. -/
theorem kleinTransport_proj (γ : Path (1 : Circle) 1) (s : unitInterval) (z : KleinFiber) :
    kleinProj (kleinTransport γ (s, z)) = γ s := by
  change circleSqrt γ s * circleSqrt γ s * z.1.1.1 = γ s
  have hz : z.1.1.1 = 1 := z.2
  rw [circleSqrt_mul_self, hz, mul_one]

/-- The transport starts at the inclusion of the fibre. -/
theorem kleinTransport_zero (γ : Path (1 : Circle) 1) (z : KleinFiber) :
    kleinTransport γ (0, z) = z.1 := by
  change kleinRotate (circleSqrt γ 0) z.1 = z.1
  rw [circleSqrt_zero, kleinRotate_one]

/-- The transport carries the pole along the section `ξ ∘ γ`. -/
theorem kleinTransport_section (γ : Path (1 : Circle) 1) (s : unitInterval) :
    kleinTransport γ (s, kleinPole) = kleinSection (γ s) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext rfl ?_))
  · change circleSqrt γ s * circleSqrt γ s * 1 = γ s
    rw [circleSqrt_mul_self, mul_one]
  · change circleSqrt γ s * (0 : ℂ) = 0
    exact mul_zero _

/-- The end map fixes the pole. -/
theorem kleinEnd_pole (γ : Path (1 : Circle) 1) : kleinEnd γ kleinPole = kleinPole := by
  rw [kleinEnd_eq]; split_ifs
  · rfl
  · exact kleinReflect_pole

/-- Each value of `kleinLift` is the transport along the loop. -/
theorem kleinLift_apply (γ : Path (1 : Circle) 1) (δ : FundamentalGroup KleinFiber kleinPole) :
    kleinLift (FundamentalGroup.fromPath (.mk γ)) δ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((Path.refl kleinPole).cast (kleinEnd_pole γ) rfl)
        (FundamentalGroup.map (kleinEnd γ) kleinPole δ) := by
  refine Eq.trans ?_ (conj_refl_cast (kleinEnd_pole γ) _).symm
  change kleinLift _ δ = FundamentalGroup.mapOfEq (kleinEnd γ) (kleinEnd_pole γ) δ
  simp only [kleinLift, MonoidHom.coe_comp, Function.comp_apply, zpowersHom_apply,
    kleinReflectAut_zpow]
  have := kleinEnd_eq γ
  split_ifs at this ⊢
  · exact ((mapOfEq_congr this _ rfl δ).trans (mapOfEq_id δ)).symm
  · exact (mapOfEq_congr this _ kleinReflect_pole δ).symm

/-- `R_B(K/S¹, ξ)` for the Klein bottle `K → S¹` with section `s ↦ (s, 1, 0)`, at `1`: the fibre
is a circle, and the generator of `π₁(S¹)` acts on `π₁(K_1)` by the reflection `σ_*`, transport
along `γ` being rotation by `√γ` (path lifting along `exp : ℝ → S¹`).
See more: simpson-moduli-ii, p. 56-57, §9.
Catalogue: rt-def-betti-representation-space-r-b-hom,
rt-def-relative-betti-representation-space-r-b. -/
def kleinRelativeBettiRepresentationSpace :
    RelativeBettiRepresentationSpace kleinProj kleinSection (fun _ => rfl) (1 : Circle) where
  lift := kleinLift
  isTransport γ := ⟨kleinTransport γ, kleinEnd γ, kleinEnd_pole γ, kleinTransport_proj γ,
    kleinTransport_zero γ, fun _ => rfl, kleinTransport_section γ, kleinLift_apply γ⟩

/-- The loop `τ ↦ exp(2πkτ)` of degree `k`. -/
def circleLoop (k : ℤ) : Path (1 : Circle) 1 where
  toFun τ := Circle.exp (k * (2 * Real.pi) * τ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The loop `τ ↦ exp(2πikτ)` has winding number `k`. -/
theorem circleWinding_circleLoop (k : ℤ) :
    circleWinding (FundamentalGroup.fromPath (.mk (circleLoop k))) = .ofAdd k := by
  have hl : circleLift (circleLoop k) = ⟨fun τ => k * (2 * Real.pi) * τ, by fun_prop⟩ :=
    ((Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨by ext τ; rfl, by simp⟩).symm
  have h := circleLift_one (circleLoop k)
  rw [hl] at h
  simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one] at h
  have := mul_right_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) h
  exact Multiplicative.toAdd.injective (Int.cast_injective this.symm)

/-- The point `(1, Re w, Im w)` of the fibre over `1`. -/
def kleinFiberPoint : C(Circle, KleinFiber) where
  toFun w := ⟨⟨(1, (w : ℂ).re, ((w : ℂ).im : ℂ)), by
    refine ⟨?_, by simp [Complex.conj_ofReal]⟩
    have := Circle.normSq_coe w
    rw [Complex.normSq_apply] at this
    rw [Complex.normSq_ofReal]
    linear_combination this⟩, rfl⟩
  continuous_toFun := by fun_prop

/-- The coordinate `(1, a, b) ↦ a + i b` of the fibre over `1`. -/
def kleinFiberCoord : C(KleinFiber, Circle) where
  toFun z := ⟨z.1.1.2.1 + z.1.1.2.2.re * Complex.I, by
    obtain ⟨⟨⟨s, a, b⟩, h₁, h₂⟩, hs⟩ := z
    change s = 1 at hs
    subst hs
    have hb : b.im = 0 := by
      have := congrArg Complex.im h₂
      simp at this
      linarith
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    rw [Complex.normSq_apply, hb] at h₁
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    linear_combination h₁⟩
  continuous_toFun := by fun_prop

/-- The coordinate of `(1, a, b)` is `a + i Re b`. -/
theorem coe_kleinFiberCoord (z : KleinFiber) :
    (kleinFiberCoord z : ℂ) = z.1.1.2.1 + z.1.1.2.2.re * Complex.I := rfl

/-- `(1, Re w, Im w)` has coordinate `w`. -/
theorem kleinFiberCoord_point (w : Circle) : kleinFiberCoord (kleinFiberPoint w) = w :=
  Circle.ext (by
    rw [coe_kleinFiberCoord]
    exact Complex.re_add_im (w : ℂ))

/-- The reflection is complex conjugation `w ↦ w⁻¹` in the coordinate. -/
theorem kleinFiberCoord_reflect_point (w : Circle) :
    kleinFiberCoord (kleinReflect (kleinFiberPoint w)) = w⁻¹ :=
  Circle.ext (by
    rw [coe_kleinFiberCoord, Circle.coe_inv_eq_conj]
    change ((w : ℂ).re : ℂ) + ((-1 : Circle) * ((w : ℂ).im : ℂ) : ℂ).re * Complex.I = _
    apply Complex.ext <;> simp)

/-- The point of the fibre at `1 ∈ S¹` is the pole. -/
theorem kleinFiberPoint_one : kleinFiberPoint 1 = kleinPole :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext (by simp [kleinFiberPoint, kleinPole,
    kleinSection]) (by simp [kleinFiberPoint, kleinPole, kleinSection]))))

/-- The pole has coordinate `1`. -/
theorem kleinFiberCoord_pole : kleinFiberCoord kleinPole = 1 := by
  rw [← kleinFiberPoint_one, kleinFiberCoord_point]

/-- The fibre circle, traversed once. -/
def kleinFiberLoop : Path kleinPole kleinPole :=
  ((circleLoop 1).map kleinFiberPoint.continuous).cast kleinFiberPoint_one.symm
    kleinFiberPoint_one.symm

/-- A loop in the fibre whose coordinate is `exp(2πikτ)` has winding number `k`. -/
theorem circleWinding_kleinFiberCoord (δ : Path kleinPole kleinPole) (k : ℤ)
    (h : ∀ τ, kleinFiberCoord (δ τ) = circleLoop k τ) :
    circleWinding (FundamentalGroup.mapOfEq kleinFiberCoord kleinFiberCoord_pole
      (FundamentalGroup.fromPath (.mk δ))) = .ofAdd k := by
  rw [← circleWinding_circleLoop k, FundamentalGroup.mapOfEq_apply,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg _ (congrArg _ (Path.ext (funext h)))

/-- The winding number of a loop in the fibre over `1`. -/
def kleinFiberWinding : FundamentalGroup KleinFiber kleinPole →* Multiplicative ℤ :=
  circleWinding.comp (FundamentalGroup.mapOfEq kleinFiberCoord kleinFiberCoord_pole)

/-- The fibre circle has winding number `1`. -/
theorem kleinFiberWinding_loop :
    kleinFiberWinding (FundamentalGroup.fromPath (.mk kleinFiberLoop)) = .ofAdd 1 :=
  circleWinding_kleinFiberCoord kleinFiberLoop 1 fun _ => kleinFiberCoord_point _

/-- Its reflection has winding number `-1`. -/
theorem kleinFiberWinding_reflect_loop :
    kleinFiberWinding (kleinReflectAut (FundamentalGroup.fromPath (.mk kleinFiberLoop))) =
      .ofAdd (-1) := by
  have hσ : kleinReflectAut (FundamentalGroup.fromPath (.mk kleinFiberLoop)) =
      FundamentalGroup.fromPath (.mk ((kleinFiberLoop.map kleinReflect.continuous).cast
        kleinReflect_pole.symm kleinReflect_pole.symm)) := by
    change FundamentalGroup.mapOfEq kleinReflect kleinReflect_pole _ = _
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  rw [hσ]
  refine circleWinding_kleinFiberCoord _ (-1) fun τ => ?_
  change kleinFiberCoord (kleinReflect (kleinFiberPoint (circleLoop 1 τ))) = _
  rw [kleinFiberCoord_reflect_point]
  simp [circleLoop]

/-- The reflection acts non-trivially on `π₁` of the fibre: it reverses the fibre circle. -/
theorem kleinReflectAut_ne_one : kleinReflectAut ≠ 1 := by
  intro h
  have h₂ := kleinFiberWinding_reflect_loop
  rw [h, MulAut.one_apply, kleinFiberWinding_loop] at h₂
  exact absurd (Multiplicative.ofAdd.injective h₂) (by decide)

/-- The standard loop has monodromy the reflection. -/
theorem kleinLift_circleLoop :
    kleinLift (FundamentalGroup.fromPath (.mk (circleLoop 1))) = kleinReflectAut := by
  simp [kleinLift, circleWinding_circleLoop]

/-- The Klein bottle's monodromy is non-trivial: `lift ≠ 1`.
Catalogue: rt-def-betti-representation-space-r-b-hom. -/
theorem kleinRelativeBettiRepresentationSpace_lift_ne_one :
    kleinRelativeBettiRepresentationSpace.lift ≠ 1 := fun h =>
  kleinReflectAut_ne_one (kleinLift_circleLoop.symm.trans (DFunLike.congr_fun h _))

/-- The multiplicative group `𝔾_m = GL_1 : A ↦ Aˣ`. -/
def unitsFunctor (k : CommRingCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map f.hom.toMonoidHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)

/-- `Hom(Γ, 𝔾_m)` is corepresented by `k[Γ^ab]`. -/
def unitsCorep (k : CommRingCat.{u}) (Γ : Type u) [Group Γ] :
    (representations Γ (unitsFunctor k)).CorepresentableBy
      (CommAlgCat.of k (MonoidAlgebra k (Abelianization Γ))) where
  homEquiv {A} :=
    { toFun := fun φ =>
        (((MonoidAlgebra.lift k A (Abelianization Γ)).symm φ.hom).toHomUnits).comp
          Abelianization.of
      invFun := fun ρ => CommAlgCat.ofHom (MonoidAlgebra.lift k A (Abelianization Γ)
        ((Units.coeHom A).comp (Abelianization.lift (show Γ →* Aˣ from ρ))))
      left_inv := fun φ => by
        refine CommAlgCat.hom_ext (MonoidAlgebra.algHom_ext (fun m => ?_) ?_)
        · obtain ⟨γ, rfl⟩ : ∃ γ, Abelianization.of γ = m := QuotientGroup.mk_surjective m
          simp [Abelianization.lift_apply_of]
        · ext
      right_inv := fun ρ => MonoidHom.ext fun γ => Units.ext (by
        simp only [MonoidHom.comp_apply, CommAlgCat.hom_ofHom, Equiv.symm_apply_apply]; rfl) }
  homEquiv_comp g φ := MonoidHom.ext fun γ => Units.ext rfl

/-- Automorphisms act on the abelianization. -/
def abelianizationAut (Γ : Type*) [Group Γ] : MulAut Γ →* MulAut (Abelianization Γ) where
  toFun := MulEquiv.abelianizationCongr
  map_one' := abelianizationCongr_refl
  map_mul' _ _ := MulEquiv.toMonoidHom_injective
    (Abelianization.hom_ext _ _ (MonoidHom.ext fun _ => rfl))

/-- Inner automorphisms act trivially on the abelianization. -/
theorem abelianizationAut_conj {Γ : Type*} [Group Γ] (c : Γ) :
    abelianizationAut Γ (MulAut.conj c) = 1 :=
  MulEquiv.toMonoidHom_injective (Abelianization.hom_ext _ _ (MonoidHom.ext fun x => by
    change Abelianization.of (c * x * c⁻¹) = Abelianization.of x
    rw [map_mul, map_mul, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]))

/-- Automorphisms with the same outer class act equally on the abelianization. -/
theorem abelianizationAut_eq_of_mk_eq {Γ : Type*} [Group Γ] {ψ ψ' : MulAut Γ}
    (h : (QuotientGroup.mk ψ : OuterAut Γ) = QuotientGroup.mk ψ') :
    abelianizationAut Γ ψ = abelianizationAut Γ ψ' := by
  have hN : Subgroup.normalClosure (Set.range (MulAut.conj : Γ →* MulAut Γ)) ≤
      (abelianizationAut Γ).ker :=
    Subgroup.normalClosure_le_normal (by rintro _ ⟨c, rfl⟩; exact abelianizationAut_conj c)
  have := hN (QuotientGroup.eq.1 h)
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
  exact this

/-- `Hom(π₁(K_1), 𝔾_m)` corepresented by `ℂ[π₁(K_1)^ab]`. -/
abbrev kleinUnitsCorep :=
  unitsCorep (CommRingCat.of ℂ) (FundamentalGroup KleinFiber kleinPole)

/-- `𝔾_m` is commutative, so every function is invariant. -/
theorem kleinConjInvariants_eq_top : conjInvariants kleinUnitsCorep = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  simp only [conjInvariants, Algebra.mem_iInf, AlgHom.mem_equalizer]
  intro A g φ
  have : (conjAction _ (unitsFunctor (CommRingCat.of ℂ))).smul A g (kleinUnitsCorep.homEquiv φ) =
      kleinUnitsCorep.homEquiv φ :=
    MonoidHom.ext fun γ => mul_inv_eq_of_eq_mul (mul_comm (show (A : Type)ˣ from g) _)
  rw [this, Equiv.symm_apply_apply]

/-- `ℂ[π₁(K_1)^ab] ≃ inv_{𝔾_m}`, all functions being invariant. -/
def kleinCoordEquiv : MonoidAlgebra ℂ (Abelianization (FundamentalGroup KleinFiber kleinPole))
    ≃ₐ[ℂ] conjInvariants kleinUnitsCorep :=
  Subalgebra.topEquiv.symm.trans (Subalgebra.equivOfEq _ _ kleinConjInvariants_eq_top.symm)

/-- `[γ]` acts on `ℂ[π₁(K_1)^ab]` through `σ_*^{deg γ}` on `π₁(K_1)^ab`. -/
def kleinModuliAction : FundamentalGroup Circle 1 →*
    (conjInvariants kleinUnitsCorep ≃ₐ[ℂ] conjInvariants kleinUnitsCorep) :=
  (AlgEquiv.autCongr kleinCoordEquiv).toMonoidHom.comp
    ((MonoidAlgebra.domCongrAut (R := ℂ) (A := ℂ)).comp
      ((abelianizationAut _).comp kleinLift))

/-- The underlying function of `kleinModuliAction`. -/
theorem kleinModuliAction_apply (γ : FundamentalGroup Circle 1)
    (h : conjInvariants kleinUnitsCorep) :
    (kleinModuliAction γ h : MonoidAlgebra ℂ (Abelianization
      (FundamentalGroup KleinFiber kleinPole))) =
      MonoidAlgebra.domCongr ℂ ℂ (abelianizationAut _ (kleinLift γ)) h := by
  simp [kleinModuliAction, kleinCoordEquiv, AlgEquiv.autCongr_apply]

/-- The outer monodromy of the Klein bottle. -/
def kleinFiberMonodromy : TopCat.FiberMonodromy kleinProj (1 : Circle) kleinPole where
  toHom := (QuotientGroup.mk' _).comp kleinLift
  isTransport γ := ⟨kleinTransport γ, kleinEnd γ, (Path.refl _).cast rfl (kleinEnd_pole γ),
    kleinLift (FundamentalGroup.fromPath (.mk γ)), kleinTransport_proj γ,
    kleinTransport_zero γ, fun _ => rfl, fun δ => (kleinLift_apply γ δ).trans rfl, rfl⟩

/-- Precomposition with `ψ` on `Hom(Γ, 𝔾_m)` is `ψ` acting on `k[Γ^ab]`. -/
theorem unitsCorep_comp {k : CommRingCat.{u}} {Γ : Type u} [Group Γ] {A : CommAlgCat.{u} k}
    (φ : CommAlgCat.of k (MonoidAlgebra k (Abelianization Γ)) ⟶ A) (ψ : MulAut Γ)
    (r : MonoidAlgebra k (Abelianization Γ)) :
    φ (MonoidAlgebra.domCongr k k (abelianizationAut Γ ψ) r) =
      (unitsCorep k Γ).homEquiv.symm (((unitsCorep k Γ).homEquiv φ).comp ψ.toMonoidHom) r := by
  suffices h : φ.hom.comp (MonoidAlgebra.domCongr k k (abelianizationAut Γ ψ)).toAlgHom =
      ((unitsCorep k Γ).homEquiv.symm
        (((unitsCorep k Γ).homEquiv φ).comp ψ.toMonoidHom)).hom from
    DFunLike.congr_fun h r
  refine MonoidAlgebra.algHom_ext (fun m => ?_) ?_
  · obtain ⟨x, rfl⟩ : ∃ x, Abelianization.of x = m := QuotientGroup.mk_surjective m
    simp only [abelianizationAut, MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.coe_comp,
      Function.comp_apply, AlgEquiv.coe_toAlgHom, MonoidAlgebra.domCongr_single,
      abelianizationCongr_of]
    change _ = MonoidAlgebra.lift k A (Abelianization Γ) ((Units.coeHom A).comp
      (Abelianization.lift
        ((((MonoidAlgebra.lift k A (Abelianization Γ)).symm φ.hom).toHomUnits.comp
          Abelianization.of).comp ψ.toMonoidHom))) (MonoidAlgebra.single (Abelianization.of x) 1)
    simp [MonoidAlgebra.lift_single, Abelianization.lift_apply_of]
  · ext

/-- `unitsCorep_comp` for the Klein bottle fibre. -/
theorem kleinUnitsCorep_comp {A : CommAlgCat.{0} (CommRingCat.of ℂ)} (φ : CommAlgCat.of ℂ
      (MonoidAlgebra ℂ (Abelianization (FundamentalGroup KleinFiber kleinPole))) ⟶ A)
    (ψ : MulAut (FundamentalGroup KleinFiber kleinPole)) (r) :
    φ (MonoidAlgebra.domCongr ℂ ℂ (abelianizationAut _ ψ) r) =
      kleinUnitsCorep.homEquiv.symm ((kleinUnitsCorep.homEquiv φ).comp ψ.toMonoidHom) r :=
  unitsCorep_comp (k := CommRingCat.of ℂ) (Γ := FundamentalGroup KleinFiber kleinPole) (A := A)
    φ ψ r

/-- `M_B(K/S¹, 𝔾_m)` for the Klein bottle `K → S¹`: the representation scheme of the fibre for
`G = 𝔾_m` is `Spec ℂ[π₁(K_1)^ab]`, and the generator of `π₁(S¹)` acts through the reflection
(`x ↦ x⁻¹` on the class of the fibre circle).
See more: simpson-moduli-ii, p. 14, prose (§6).
Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
def kleinRelativeBettiModuliSpace :
    RelativeBettiModuliSpace kleinProj (1 : Circle) kleinPole kleinUnitsCorep where
  monodromy := kleinFiberMonodromy
  action := kleinModuliAction
  action_spec γ ψ hψ h A φ := by
    have hab : abelianizationAut _ ψ = abelianizationAut _ (kleinLift γ) :=
      abelianizationAut_eq_of_mk_eq hψ
    refine Eq.trans ?_ (kleinUnitsCorep_comp φ ψ h)
    rw [kleinModuliAction_apply]
    exact congrArg (fun a => φ (MonoidAlgebra.domCongr ℂ ℂ a (h : MonoidAlgebra ℂ
      (Abelianization (FundamentalGroup KleinFiber kleinPole))))) hab.symm

/-- On `ℂ[π₁(K_1)^ab]` the standard loop acts by `x ↦ x⁻¹` on the class of the fibre circle.
Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
theorem kleinModuliAction_circleLoop :
    (kleinModuliAction (FundamentalGroup.fromPath (.mk (circleLoop 1)))
      (kleinCoordEquiv (MonoidAlgebra.single
        (Abelianization.of (FundamentalGroup.fromPath (.mk kleinFiberLoop))) 1)) :
      MonoidAlgebra ℂ (Abelianization (FundamentalGroup KleinFiber kleinPole))) =
      MonoidAlgebra.single (Abelianization.of
        (kleinReflectAut (FundamentalGroup.fromPath (.mk kleinFiberLoop)))) 1 := by
  rw [kleinModuliAction_apply, kleinLift_circleLoop]
  simp [kleinCoordEquiv, abelianizationAut]

/-- `kleinCoordEquiv` is the identity on functions. -/
theorem coe_kleinCoordEquiv
    (r : MonoidAlgebra ℂ (Abelianization (FundamentalGroup KleinFiber kleinPole))) :
    (kleinCoordEquiv r : MonoidAlgebra ℂ _) = r := rfl

/-- The moduli action is non-trivial. -/
theorem kleinModuliAction_ne_one : kleinModuliAction ≠ 1 := by
  intro h
  have hγ : kleinModuliAction (FundamentalGroup.fromPath (.mk (circleLoop 1))) = 1 :=
    DFunLike.congr_fun h _
  have h₁ := kleinModuliAction_circleLoop
  rw [hγ, AlgEquiv.one_apply, coe_kleinCoordEquiv] at h₁
  have h₃ := congrArg (Abelianization.lift kleinFiberWinding)
    ((MonoidAlgebra.single_left_inj (r := (1 : ℂ)) one_ne_zero).1 h₁)
  simp only [Abelianization.lift_apply_of, kleinFiberWinding_loop,
    kleinFiberWinding_reflect_loop] at h₃
  exact absurd (Multiplicative.ofAdd.injective h₃) (by decide)

/-- The Klein bottle's outer monodromy acts non-trivially on `M_B(K_1, 𝔾_m)`: `action ≠ 1`.
Catalogue: rt-def-relative-betti-moduli-space-m-b. -/
theorem kleinRelativeBettiModuliSpace_action_ne_one :
    kleinRelativeBettiModuliSpace.action ≠ 1 :=
  kleinModuliAction_ne_one

end

end AlgebraicGeometry.Space

