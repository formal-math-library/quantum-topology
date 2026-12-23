import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Canon.AlgebraicGeometry.RanSpace.HorizontalSection
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.Matrix.Mul

noncomputable section

open CategoryTheory Opposite HopfAlgebra Algebra.TensorProduct WithConv AlgebraicGeometry
open scoped TensorProduct

universe u v w

namespace LoopSpaceSanity

section Jets

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R] (x : B →ₐ[k] R)

/-- The jet scheme of `X` over itself is `X`: over every point there is exactly one jet. -/
theorem jetSchemePoints_self_unique : Nonempty (Unique (JetSchemePoints k B B x)) :=
  ⟨{ default := Algebra.ofId _ _, uniq := fun _ => Subsingleton.elim _ _ }⟩

/-- The jets of the affine line `A¹_X` over `x` are the functions on the formal disc `D_x`. -/
theorem jetSchemePoints_polynomial :
    Nonempty (JetSchemePoints k B (Polynomial B) x ≃ MeromorphicJets.FormalDisc x) :=
  ⟨{ toFun := fun f => f Polynomial.X
     invFun := fun a => Polynomial.aeval a
     left_inv := fun _ => Polynomial.algHom_ext (Polynomial.aeval_X _)
     right_inv := fun a => Polynomial.aeval_X a }⟩

variable (k B) in
/-- `O_X` as a `D_X`-algebra, `∇_ξ = ξ`. -/
def tautologicalDAlgebra : Algebra.DAlgebra k B B where
  conn :=
    { toFun := fun ξ => (ξ : B →ₗ[k] B)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  conn_algebraMap _ _ := rfl
  conn_mul ξ x y := by
    change ξ (x * y) = ξ x * y + x * ξ y
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  conn_lie _ _ := Derivation.commutator_coe_linear_map

variable (k B) in
/-- `J(O_X) = O_X`: `O_X` is the initial commutative `D_X`-algebra. -/
theorem isJetAlgebra_self : IsJetAlgebra k B B B (tautologicalDAlgebra k B) (AlgHom.id B B) := by
  intro C _ _ _ _ DC
  refine ⟨fun f g _ => Subtype.ext (Subsingleton.elim _ _), fun g => ⟨⟨g, fun ξ y => ?_⟩, ?_⟩⟩
  · have e : ∀ z, g z = algebraMap B C z := fun z => g.commutes z
    rw [e, e]
    exact (DC.conn_algebraMap ξ y).symm
  · exact AlgHom.comp_id g

variable (k B) in
/-- Exclusion: `O_X` with `u = ev_0` is not `J(A¹_X)`. The `D_X`-algebra maps `O_X → O_X` are a
point, while the `O_X`-algebra maps `O_X[T] → O_X` are `O_X` (here `ev_1` is not `ev_0`). -/
theorem not_isJetAlgebra_polynomial [Nontrivial B] :
    ¬ IsJetAlgebra k B (Polynomial B) B (tautologicalDAlgebra k B) (Polynomial.aeval 0) := by
  intro h
  obtain ⟨f, hf⟩ := (h B (tautologicalDAlgebra k B)).2 (Polynomial.aeval 1)
  have h1 := congrArg (fun g : Polynomial B →ₐ[B] B => g Polynomial.X) hf
  simp only [AlgHom.comp_apply, Polynomial.aeval_X, map_zero] at h1
  exact zero_ne_one h1

/-- The points of `Spec(JA)` over `x` with values in the disc: for any `D_X`-structure on `O(D_x)`,
the `D_X`-algebra maps `JA → O(D_x)` are the jets `JetSchemePoints k B A x`. -/
theorem jetSchemePoints_equiv_of_isJetAlgebra {A : Type u} [CommRing A] [Algebra B A]
    {JA : Type u} [CommRing JA] [Algebra B JA] [Algebra k JA] [IsScalarTower k B JA]
    {D : Algebra.DAlgebra k B JA} {u : A →ₐ[B] JA} (hJ : IsJetAlgebra k B A JA D u)
    (DC : Algebra.DAlgebra k B (MeromorphicJets.FormalDisc x)) :
    Nonempty ({f : JA →ₐ[B] MeromorphicJets.FormalDisc x //
      ∀ ξ y, f (D.conn ξ y) = DC.conn ξ (f y)} ≃ JetSchemePoints k B A x) :=
  ⟨Equiv.ofBijective _ (hJ _ DC)⟩

end Jets

section MultiPoint

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B] {R : Type u} [CommRing R]
  [Algebra k R] {I : Type*} [Fintype I]

/-- At one point the multi-point disc is the disc `D_x`: the ideal is the graph ideal of `x`. -/
theorem multiGraphIdeal_unique (x : B →ₐ[k] R) :
    MeromorphicJets.multiGraphIdeal (fun _ : Unit => x) = MeromorphicJets.graphIdeal x :=
  Fintype.prod_unique _

/-- For `I = ∅` the union of the graphs is empty: the ideal is the unit ideal. -/
theorem multiGraphIdeal_empty (x : Empty → B →ₐ[k] R) :
    MeromorphicJets.multiGraphIdeal x = ⊤ := by
  rw [MeromorphicJets.multiGraphIdeal, Finset.univ_eq_empty, Finset.prod_empty, Ideal.one_eq_top]

/-- For `I ⊔ J` the divisor is the sum `Σ_I x_i + Σ_J y_j`: the ideals multiply. -/
theorem multiGraphIdeal_sum {J : Type*} [Fintype J] (x : I → B →ₐ[k] R) (y : J → B →ₐ[k] R) :
    MeromorphicJets.multiGraphIdeal (Sum.elim x y) =
      MeromorphicJets.multiGraphIdeal x * MeromorphicJets.multiGraphIdeal y :=
  Fintype.prod_sum_type _

variable (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- Over no points the disc is the zero ring (completion along the unit ideal), so
`LG_{+,Σ^∅}` is trivial. -/
theorem multiPointArcGroup_empty_subsingleton (x : Empty → B →ₐ[k] R) :
    Subsingleton (MultiPointArcGroup k B H x) := by
  have key : ∀ J : Ideal (B ⊗[k] R), J = ⊤ → Subsingleton (AdicCompletion J (B ⊗[k] R)) := by
    rintro _ rfl
    exact IsHausdorff.subsingleton (R := B ⊗[k] R) (M := AdicCompletion ⊤ (B ⊗[k] R))
      inferInstance
  have := key _ (multiGraphIdeal_empty x)
  exact ⟨fun a b => Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))⟩

/-- The elements of the completion along an ideal `J` dividing a power of `J`, the pole
submonoid of `multiPoleSubmonoid` and `poleSubmonoid` as a function of the ideal alone. -/
def poleSubmonoidOf (J : Ideal (B ⊗[k] R)) : Submonoid (AdicCompletion J (B ⊗[k] R)) where
  carrier := {f | ∃ n : ℕ, J.map (algebraMap (B ⊗[k] R) (AdicCompletion J (B ⊗[k] R))) ^ n ≤
    Ideal.span {f}}
  one_mem' := ⟨0, by simp only [pow_zero, Ideal.span_singleton_one, Ideal.one_eq_top, le_top]⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by
      rw [pow_add, ← Ideal.span_singleton_mul_span_singleton]; exact Ideal.mul_mono hm hn⟩

/-- At one point `LG_{Σ^I}` is the upstream one-point loop group `G(D_x^*)`: the multi-point
punctured disc over `I = Unit` is the punctured disc `D_x^*`. -/
theorem multiPointLoopGroup_unique (x : B →ₐ[k] R) :
    Nonempty (MultiPointLoopGroup k B H (fun _ : Unit => x) ≃* MeromorphicLoopGroup k B H x) := by
  have key : ∀ J, J = MeromorphicJets.graphIdeal x →
      Nonempty (Points B (B ⊗[k] H) (Localization (poleSubmonoidOf J)) ≃*
        Points B (B ⊗[k] H) (Localization (poleSubmonoidOf (MeromorphicJets.graphIdeal x)))) := by
    rintro _ rfl
    exact ⟨MulEquiv.refl _⟩
  exact key _ (multiGraphIdeal_unique x)

/-- The fibre `LG_{Σ^x}` of `LG^fact` over `x ∈ Ran_Σ(R)`. -/
abbrev ranLoopFibre (x : RanPoints (B →ₐ[k] R)) : Type u :=
  letI : Fintype x.1 := x.2.1.fintype
  MultiPointLoopGroup k B H fun i : x.1 => i.1

/-- Over a one-point configuration `{x} ∈ Ran_Σ(R)`, the fibre of `LG^fact` is the one-point loop
group `G(D_x^*)`. -/
theorem ranLoopFibre_singleton (x : B →ₐ[k] R) :
    Nonempty (ranLoopFibre H (RanPoints.singleton x) ≃* MeromorphicLoopGroup k B H x) := by
  let _ : Fintype (RanPoints.singleton x).1 := (RanPoints.singleton x).2.1.fintype
  have e : MeromorphicJets.multiGraphIdeal (fun i : (RanPoints.singleton x).1 => i.1) =
      MeromorphicJets.graphIdeal x := by
    have : Unique (RanPoints.singleton x).1 := Set.uniqueSingleton x
    rw [MeromorphicJets.multiGraphIdeal, Fintype.prod_unique]
    exact congrArg _ (Set.mem_singleton_iff.1 (default : (RanPoints.singleton x).1).2)
  have key : ∀ J, J = MeromorphicJets.graphIdeal x →
      Nonempty (Points B (B ⊗[k] H) (Localization (poleSubmonoidOf J)) ≃*
        Points B (B ⊗[k] H) (Localization (poleSubmonoidOf (MeromorphicJets.graphIdeal x)))) := by
    rintro _ rfl
    exact ⟨MulEquiv.refl _⟩
  exact key _ e

/-- The inclusion `LG^fact_+ → LG^fact` lies over `Ran_Σ`: it keeps the configuration `x`. -/
theorem toRanLoopGroup_fst (p : RanArcGroup k B H R) :
    (RanArcGroup.toRanLoopGroup k B H R p).1 = p.1 :=
  rfl

/-- The inclusion `LG^fact_+ → LG^fact` sends the identity over `x` to the identity over `x`. -/
theorem toRanLoopGroup_one (x : RanPoints (B →ₐ[k] R)) :
    letI : Fintype x.1 := x.2.1.fintype
    RanArcGroup.toRanLoopGroup k B H R ⟨x, (1 : MultiPointArcGroup k B H fun i : x.1 => i.1)⟩ =
      ⟨x, (1 : MultiPointLoopGroup k B H fun i : x.1 => i.1)⟩ :=
  letI : Fintype x.1 := x.2.1.fintype
  Sigma.ext rfl (heq_of_eq (map_one (MultiPointArcGroup.toLoopGroup H fun i : x.1 => i.1)))

/-- In the regime where the inverted elements of `D_{x_I}` are non-zero-divisors, the map
`LG_{+,Σ^I} → LG_{Σ^I}` is injective: the arc group is a subgroup. -/
theorem multiPointArcGroup_toLoopGroup_injective (x : I → B →ₐ[k] R)
    (hx : MeromorphicJets.multiPoleSubmonoid x ≤ nonZeroDivisors _) :
    Function.Injective (MultiPointArcGroup.toLoopGroup H x) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y =>
    IsLocalization.injective (MeromorphicJets.MultiPuncturedDisc x) hx
      (congrArg (fun g : MultiPointLoopGroup k B H x => g.val.ofConv y) h)))

/-- Off the regime the loop group collapses: where `0` is inverted (e.g. `B = k`, graph ideal `0`),
`D_{x_I}^*` is the zero ring and `LG_{Σ^I}` is trivial, so `toLoopGroup` is not injective as soon
as `LG_{+,Σ^I}` is not. -/
theorem multiPointLoopGroup_subsingleton_of_zero_mem (x : I → B →ₐ[k] R)
    (h0 : (0 : MeromorphicJets.MultiFormalDisc x) ∈ MeromorphicJets.multiPoleSubmonoid x) :
    Subsingleton (MultiPointLoopGroup k B H x) := by
  have : Subsingleton (MeromorphicJets.MultiPuncturedDisc x) :=
    (IsLocalization.uniqueOfZeroMem (S := MeromorphicJets.MultiPuncturedDisc x) h0).instSubsingleton
  exact ⟨fun a b => Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    Subsingleton.elim _ _))⟩

/-- Base change of multi-point discs along the identity of `R` is the identity. -/
theorem multiFormalDiscMap_id (x : I → B →ₐ[k] R) (z : MeromorphicJets.MultiFormalDisc x) :
    MeromorphicJets.multiFormalDiscMap (AlgHom.id k R) x z = z :=
  (AdicCompletion.mapAlgHom_congr (f' := AlgHom.id B (B ⊗[k] R))
    (fun s => congrArg (fun f : B ⊗[k] R →ₐ[B] B ⊗[k] R => f s)
      Algebra.TensorProduct.map_id) _ (fun n => ⟨n, fun _ ha => ha⟩) z).trans
    (AdicCompletion.mapAlgHom_id _ z)

/-- Base change of multi-point discs is compatible with composition `R → R' → R''`. -/
theorem multiFormalDiscMap_comp {R' R'' : Type u} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (φ : R →ₐ[k] R') (ψ : R' →ₐ[k] R'') (x : I → B →ₐ[k] R)
    (z : MeromorphicJets.MultiFormalDisc x) :
    MeromorphicJets.multiFormalDiscMap ψ (fun i => φ.comp (x i))
        (MeromorphicJets.multiFormalDiscMap φ x z) =
      MeromorphicJets.multiFormalDiscMap (ψ.comp φ) x z :=
  (AdicCompletion.mapAlgHom_comp _ _ _ _ z).trans
    (AdicCompletion.mapAlgHom_congr (fun s => congrArg
      (fun f : B ⊗[k] R →ₐ[B] B ⊗[k] R'' => f s)
      (Algebra.TensorProduct.map_comp (AlgHom.id B B) (AlgHom.id B B) ψ φ).symm) _ _ z)

/-- Base change of arc groups along the identity of `R` is the identity. -/
theorem multiPointArcGroupMap_id (x : I → B →ₐ[k] R) (g : MultiPointArcGroup k B H x) :
    multiPointArcGroupMap k B H (AlgHom.id k R) x g = g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y =>
    multiFormalDiscMap_id x (g.val.ofConv y)))

/-- Base change of arc groups is compatible with composition `R → R' → R''`: `R ↦ LG_{+,Σ^I}` is a
prestack of groups over `(Spec B)^I`. -/
theorem multiPointArcGroupMap_comp {R' R'' : Type u} [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] (φ : R →ₐ[k] R') (ψ : R' →ₐ[k] R'') (x : I → B →ₐ[k] R)
    (g : MultiPointArcGroup k B H x) :
    multiPointArcGroupMap k B H ψ (fun i => φ.comp (x i)) (multiPointArcGroupMap k B H φ x g) =
      multiPointArcGroupMap k B H (ψ.comp φ) x g :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun y =>
    multiFormalDiscMap_comp φ ψ x (g.val.ofConv y)))

end MultiPoint

section Collapse

/-- Off the regime: over `B = k` the graph ideal is `0`, so `0` is inverted, `D_x^*` is the zero
ring and `LG_{Σ^I}` is trivial at every one-point `x`. -/
theorem multiPointLoopGroup_base_subsingleton {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (H : Type u) [CommRing H] [HopfAlgebra k H] (x : Unit → k →ₐ[k] R) :
    Subsingleton (MultiPointLoopGroup k k H x) := by
  refine multiPointLoopGroup_subsingleton_of_zero_mem H x ⟨1, ?_⟩
  have hker : MeromorphicJets.multiGraphIdeal x = ⊥ := by
    rw [MeromorphicJets.multiGraphIdeal, Fintype.prod_unique, MeromorphicJets.graphIdeal,
      RingHom.ker_eq_bot_iff_eq_zero]
    intro a ha
    have e : (Algebra.TensorProduct.productMap (x default) (AlgHom.id k R) : k ⊗[k] R →ₐ[k] R) =
        (Algebra.TensorProduct.lid k R).toAlgHom :=
      Algebra.TensorProduct.ext' fun c r => by
        change x default c * r = Algebra.TensorProduct.lid k R (c ⊗ₜ r)
        rw [Algebra.TensorProduct.lid_tmul, Algebra.smul_def, ← AlgHom.commutes (x default) c]
        rfl
    have ha' : Algebra.TensorProduct.lid k R a = 0 := by
      rw [← ha]; exact (congrArg (fun f : k ⊗[k] R →ₐ[k] R => f a) e).symm
    exact (Algebra.TensorProduct.lid k R).injective (ha'.trans (map_zero _).symm)
  rw [pow_one, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [hker, Ideal.mem_bot] at ha
  rw [ha, Ideal.mem_comap, map_zero]
  exact Ideal.zero_mem _

end Collapse

section BaseChange

open LaurentPolynomial

/-- Base change of `G_m`-arc groups is not the trivial homomorphism: over `B = k = R = ℚ` at the
point `x = id`, the point `T ↦ 2` of `G_m(D_x)` is carried to a point other than `1`. -/
theorem multiPointArcGroupMap_exists_ne_one :
    ∃ g : MultiPointArcGroup ℚ ℚ ℚ[T;T⁻¹] (fun _ : Unit => AlgHom.id ℚ ℚ),
      multiPointArcGroupMap ℚ ℚ ℚ[T;T⁻¹] (AlgHom.id ℚ ℚ) (fun _ : Unit => AlgHom.id ℚ ℚ) g ≠ 1 := by
  let D := MeromorphicJets.MultiFormalDisc (k := ℚ) (B := ℚ) (fun _ : Unit => AlgHom.id ℚ ℚ)
  have hD : (1 : D) ≠ 0 := by
    intro h
    have h1 := congrArg (AdicCompletion.evalₐ
      (MeromorphicJets.multiGraphIdeal (k := ℚ) (B := ℚ) (fun _ : Unit => AlgHom.id ℚ ℚ)) 1) h
    rw [map_one, map_zero, eq_comm, Ideal.Quotient.zero_eq_one_iff, pow_one,
      Ideal.eq_top_iff_one] at h1
    rw [MeromorphicJets.multiGraphIdeal, Fintype.prod_unique, MeromorphicJets.graphIdeal,
      RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  let v : Dˣ := Units.map (algebraMap ℚ D).toMonoidHom (Units.mk0 2 two_ne_zero)
  let u : ℚ[T;T⁻¹] →ₐ[ℚ] D :=
    AddMonoidAlgebra.lift ℚ D ℤ ((Units.coeHom D).comp (zpowersHom Dˣ v))
  let f : ℚ ⊗[ℚ] ℚ[T;T⁻¹] →ₐ[ℚ] D :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ D) u fun _ _ => Commute.all _ _
  have hf : f (1 ⊗ₜ T 1) = algebraMap ℚ D 2 := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change AddMonoidAlgebra.lift ℚ D ℤ _ (AddMonoidAlgebra.single 1 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, zpowersHom_apply,
      toAdd_ofAdd, zpow_one, Units.coeHom_apply]
    rfl
  refine ⟨Points.ofAlgHom _ _ f, fun h => ?_⟩
  have h2 := congrArg (fun g : MultiPointArcGroup ℚ ℚ ℚ[T;T⁻¹]
    (fun _ : Unit => (AlgHom.id ℚ ℚ).comp (AlgHom.id ℚ ℚ)) => g.val.ofConv (1 ⊗ₜ T 1)) h
  have e1 : (multiPointArcGroupMap ℚ ℚ ℚ[T;T⁻¹] (AlgHom.id ℚ ℚ) (fun _ : Unit => AlgHom.id ℚ ℚ)
      (Points.ofAlgHom _ _ f)).val.ofConv (1 ⊗ₜ T 1) = f (1 ⊗ₜ T 1) :=
    multiFormalDiscMap_id (fun _ : Unit => AlgHom.id ℚ ℚ) (f (1 ⊗ₜ T 1))
  simp only [e1, hf, Units.val_one] at h2
  have h3 : algebraMap ℚ D 2 =
      algebraMap ℚ D (Coalgebra.counit (R := ℚ) ((1 : ℚ) ⊗ₜ[ℚ] (T 1 : ℚ[T;T⁻¹]))) := h2
  rw [_root_.TensorProduct.counit_tmul, counit_T, one_smul, Bialgebra.counit_one, map_one,
    map_ofNat] at h3
  exact hD (by linear_combination h3)

end BaseChange

section Action

variable {k : Type u} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {A : Type*} [CommRing A] [Algebra k A] (ρ : RightCoaction k H A)
  {K : Type*} [CommRing K] [Algebra k K]

/-- The identity of `G` acts trivially: `x·1 = x`. -/
theorem act_one (x : A →ₐ[k] K) : ρ.act x 1 = x := by
  have h : productMap x ((1 : Points k H K).val.ofConv) =
      x.comp ((Algebra.TensorProduct.rid k k A).toAlgHom.comp
        (map (AlgHom.id k A) (Bialgebra.counitAlgHom k H))) := by
    ext a
    · simp
    · simp [AlgHom.convOne_def, Algebra.algebraMap_eq_smul_one]
  rw [RightCoaction.act, h, AlgHom.comp_assoc, AlgHom.comp_assoc, ρ.counit, AlgHom.comp_id]

/-- The action is a right action: `(x·g)·h = x·(gh)`. -/
theorem act_act (x : A →ₐ[k] K) (g h : Points k H K) :
    ρ.act (ρ.act x g) h = ρ.act x (g * h) := by
  have e1 : productMap ((productMap x g.val.ofConv).comp ρ.coact) h.val.ofConv =
      (productMap (productMap x g.val.ofConv) h.val.ofConv).comp
        (map ρ.coact (AlgHom.id k H)) := by
    ext a <;> simp
  have e2 : productMap (productMap x g.val.ofConv) h.val.ofConv =
      (productMap x (productMap g.val.ofConv h.val.ofConv)).comp
        (Algebra.TensorProduct.assoc k k k A H H).toAlgHom := by
    ext a <;> simp [Algebra.TensorProduct.one_def]
  have e3 : (g * h).val.ofConv =
      (productMap g.val.ofConv h.val.ofConv).comp (Bialgebra.comulAlgHom k H) := by
    rw [Units.val_mul, AlgHom.convMul_def, productMap_eq_comp_map]; rfl
  have e4 : productMap x ((productMap g.val.ofConv h.val.ofConv).comp (Bialgebra.comulAlgHom k H)) =
      (productMap x (productMap g.val.ofConv h.val.ofConv)).comp
        (map (AlgHom.id k A) (Bialgebra.comulAlgHom k H)) := by
    ext a <;> simp
  simp only [RightCoaction.act]
  rw [e1, e2, e3, e4]
  simp only [AlgHom.comp_assoc, ρ.coassoc]

/-- The action commutes with base change `K → K'` (e.g. `X_O → X_F` is `G_O`-equivariant). -/
theorem comp_act {K' : Type*} [CommRing K'] [Algebra k K'] (φ : K →ₐ[k] K') (x : A →ₐ[k] K)
    (g : Points k H K) : φ.comp (ρ.act x g) = ρ.act (φ.comp x) (pointsMap k H φ g) := by
  simp only [RightCoaction.act, ← AlgHom.comp_assoc]
  congr 1
  ext a
  · simp
  · simp [pointsMap]

/-- `LX_{Σ^I}` with its `LG_{Σ^I}`-action is `act` at `K = D_{x_I}^*`: the identity acts
trivially there. -/
theorem act_one_multiPuncturedDisc {k' B R : Type u} [CommRing k'] [CommRing B] [Algebra k' B]
    [CommRing R] [Algebra k' R] {I : Type*} [Fintype I] {H' A' : Type u} [CommRing H']
    [HopfAlgebra k' H'] [CommRing A'] [Algebra k' A'] (ρ' : RightCoaction k' H' A')
    (x : I → B →ₐ[k'] R) (y : A' →ₐ[k'] MeromorphicJets.MultiPuncturedDisc x) :
    ρ'.act y 1 = y :=
  act_one ρ' y

variable (k H)

/-- The (unique) action of `G` on the point `Spec k`. -/
def trivialPoint : RightCoaction k H k where
  coact := Algebra.ofId k (k ⊗[k] H)
  coassoc := Subsingleton.elim _ _
  counit := Subsingleton.elim _ _

/-- The right regular action of `G` on itself, `ρ = Δ`. -/
def regular : RightCoaction k H H where
  coact := Bialgebra.comulAlgHom k H
  coassoc := by
    apply AlgHom.toLinearMap_injective
    simp [coassoc_simps]
  counit := by
    refine AlgHom.ext fun a => ?_
    have e : ∀ z : H ⊗[k] H, map (AlgHom.id k H) (Bialgebra.counitAlgHom k H) z =
        (Coalgebra.counit (R := k) (A := H)).lTensor H z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => rfl
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, Coalgebra.lTensor_counit_comul]
    simp

variable {k H}

theorem act_regular (x : H →ₐ[k] K) (g : Points k H K) :
    toConv ((regular k H).act x g) = toConv x * g.val := by
  rw [AlgHom.convMul_def]
  simp only [RightCoaction.act, regular, productMap_eq_comp_map]
  rfl

/-- Dictionary of sides: `g • x := x·g⁻¹` is a LEFT action of `G(K)` on `X(K)` (the printed
`LG ↷ LX` on the left), from the right action `act`: `1 • x = x` and `g • (h • x) = (g h) • x`. -/
theorem act_inv_isLeftAction (x : A →ₐ[k] K) (g h : Points k H K) :
    ρ.act x 1⁻¹ = x ∧ ρ.act (ρ.act x h⁻¹) g⁻¹ = ρ.act x (g * h)⁻¹ := by
  rw [inv_one, mul_inv_rev]
  exact ⟨act_one ρ x, act_act ρ x h⁻¹ g⁻¹⟩

end Action

section Grassmannian

variable {k : Type u} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {R : Type*} [CommRing R] [Algebra k R]

theorem val_ofAlgHom {K : Type*} [CommRing K] [Algebra k K] (z : H →ₐ[k] K) :
    (Points.ofAlgHom k H z).val = toConv z := by
  rfl

theorem toLoopGroup_ofAlgHom (z : H →ₐ[k] PowerSeries R) :
    ArcGroup.toLoopGroup k H R (Points.ofAlgHom k H z) =
      Points.ofAlgHom k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp z) :=
  Units.ext (by rw [val_ofAlgHom]; rfl)

/-- For `X = pt`, `Gr_X → Gr_G` is surjective: `Gr_pt = Gr_G`. -/
theorem relativeGrassmannian_point (L : AffineGrassmannian k H R) :
    ∃ p ∈ (trivialPoint k H).relativeGrassmannian R, p.2 = L := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective L
  exact ⟨(Algebra.ofId k _, QuotientGroup.mk g), ⟨g, rfl, Algebra.ofId k _, Subsingleton.elim _ _⟩,
    rfl⟩

/-- The case `X = H\G` with `H = 1`, i.e. `X = G` with the right regular action: every
point of `Gr_X` lies over the base point of `Gr_G`, so `Gr_X/G_O = pt = H_O\H_F/H_O`. -/
theorem relativeGrassmannian_regular (p) (hp : p ∈ (regular k H).relativeGrassmannian R) :
    p.2 = QuotientGroup.mk 1 := by
  obtain ⟨g, hg, y, hy⟩ := hp
  have key : Points.ofAlgHom k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp y) =
      Points.ofAlgHom k H ((LaurentSeries.ofPowerSeriesAlgHom k R).comp p.1) * g :=
    Units.ext (by rw [Units.val_mul, val_ofAlgHom, val_ofAlgHom, hy, act_regular])
  rw [← hg, QuotientGroup.eq, mul_one]
  refine MonoidHom.mem_range.2 ⟨(Points.ofAlgHom k H y)⁻¹ * Points.ofAlgHom k H p.1, ?_⟩
  rw [map_mul, map_inv, toLoopGroup_ofAlgHom, toLoopGroup_ofAlgHom, key, mul_inv_rev,
    inv_mul_cancel_right]

/-- For `X = pt`, `Gr^X_{F,O} = G_O\G_F`: `(∗, g)` and `(∗, hg)` agree for `h ∈ G_O`. -/
theorem contractedArcProduct_point (x : k →ₐ[k] PowerSeries R) (g : LoopGroup k H R)
    (h : ArcGroup k H R) :
    (Quot.mk _ (x, g) : (trivialPoint k H).ContractedArcProduct R) =
      Quot.mk _ (x, ArcGroup.toLoopGroup k H R h * g) :=
  Quot.sound ⟨h⁻¹, Prod.ext (Subsingleton.elim _ _) (by rw [inv_inv])⟩

/-- For `X = pt`, `Gr^X_{F,O} → G_O\G_F` is injective: `(∗, g) ~ (∗, g')` only if `g' ∈ G_O g`. -/
theorem contractedArcProduct_point_exact (x : k →ₐ[k] PowerSeries R) (g g' : LoopGroup k H R)
    (e : (Quot.mk _ (x, g) : (trivialPoint k H).ContractedArcProduct R) = Quot.mk _ (x, g')) :
    ∃ h : ArcGroup k H R, g' = ArcGroup.toLoopGroup k H R h * g := by
  suffices ∀ p q, Relation.EqvGen (fun p q : (k →ₐ[k] PowerSeries R) × LoopGroup k H R =>
      ∃ h : ArcGroup k H R, q = ((trivialPoint k H).act p.1 h,
        ArcGroup.toLoopGroup k H R h⁻¹ * p.2)) p q →
      ∃ h : ArcGroup k H R, q.2 = ArcGroup.toLoopGroup k H R h * p.2 from
    this _ _ (Quot.eqvGen_exact e)
  intro p q hpq
  induction hpq with
  | rel p q hr =>
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h⁻¹, rfl⟩
  | refl p => exact ⟨1, by rw [map_one, one_mul]⟩
  | symm p q _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨h⁻¹, by rw [hh, map_inv, inv_mul_cancel_left]⟩
  | trans p q r _ _ ih1 ih2 =>
    obtain ⟨h1, e1⟩ := ih1
    obtain ⟨h2, e2⟩ := ih2
    exact ⟨h2 * h1, by rw [e2, e1, map_mul, mul_assoc]⟩

/-- For `X = G`, `Gr^X_{F,O} = G_F`: `(x, g) ~ (1, xg)`. -/
theorem contractedArcProduct_regular (x : H →ₐ[k] PowerSeries R) (g : LoopGroup k H R) :
    (Quot.mk _ (x, g) : (regular k H).ContractedArcProduct R) =
      Quot.mk _ ((1 : WithConv (H →ₐ[k] PowerSeries R)).ofConv,
        ArcGroup.toLoopGroup k H R (Points.ofAlgHom k H x) * g) := by
  refine Quot.sound ⟨(Points.ofAlgHom k H x)⁻¹, Prod.ext ?_ (by rw [inv_inv])⟩
  have key : toConv ((regular k H).act x (Points.ofAlgHom k H x)⁻¹) = 1 := by
    rw [act_regular, ← val_ofAlgHom x, Units.mul_inv]
  rw [← key]

/-- For `X = pt`, `Gr^X_F = G_O\G_F`: `(∗, g)` and `(∗, hg)` agree for `h ∈ G_O`. -/
theorem contractedLoopProduct_point (x : k →ₐ[k] LaurentSeries R) (g : LoopGroup k H R)
    (h : ArcGroup k H R) :
    (Quot.mk _ (x, g) : (trivialPoint k H).ContractedLoopProduct R) =
      Quot.mk _ (x, ArcGroup.toLoopGroup k H R h * g) :=
  Quot.sound ⟨h⁻¹, Prod.ext (Subsingleton.elim _ _) (by rw [inv_inv])⟩

/-- For `X = pt`, `Gr^X_F → G_O\G_F` is injective: `(∗, g) ~ (∗, g')` only if `g' ∈ G_O g`. -/
theorem contractedLoopProduct_point_exact (x : k →ₐ[k] LaurentSeries R) (g g' : LoopGroup k H R)
    (e : (Quot.mk _ (x, g) : (trivialPoint k H).ContractedLoopProduct R) = Quot.mk _ (x, g')) :
    ∃ h : ArcGroup k H R, g' = ArcGroup.toLoopGroup k H R h * g := by
  suffices ∀ p q, Relation.EqvGen (fun p q : (k →ₐ[k] LaurentSeries R) × LoopGroup k H R =>
      ∃ h : ArcGroup k H R, q = ((trivialPoint k H).act p.1 (ArcGroup.toLoopGroup k H R h),
        ArcGroup.toLoopGroup k H R h⁻¹ * p.2)) p q →
      ∃ h : ArcGroup k H R, q.2 = ArcGroup.toLoopGroup k H R h * p.2 from
    this _ _ (Quot.eqvGen_exact e)
  intro p q hpq
  induction hpq with
  | rel p q hr =>
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h⁻¹, rfl⟩
  | refl p => exact ⟨1, by rw [map_one, one_mul]⟩
  | symm p q _ ih =>
    obtain ⟨h, hh⟩ := ih
    exact ⟨h⁻¹, by rw [hh, map_inv, inv_mul_cancel_left]⟩
  | trans p q r _ _ ih1 ih2 =>
    obtain ⟨h1, e1⟩ := ih1
    obtain ⟨h2, e2⟩ := ih2
    exact ⟨h2 * h1, by rw [e2, e1, map_mul, mul_assoc]⟩

/-- For `X = G`, an arc `x ∈ G_O ⊆ X_F` is absorbed: `(x, g) ~ (1, xg)` in `Gr^X_F`. -/
theorem contractedLoopProduct_regular (x : H →ₐ[k] PowerSeries R) (g : LoopGroup k H R) :
    (Quot.mk _ ((LaurentSeries.ofPowerSeriesAlgHom k R).comp x, g) :
        (regular k H).ContractedLoopProduct R) =
      Quot.mk _ ((1 : WithConv (H →ₐ[k] LaurentSeries R)).ofConv,
        ArcGroup.toLoopGroup k H R (Points.ofAlgHom k H x) * g) := by
  refine Quot.sound ⟨(Points.ofAlgHom k H x)⁻¹, Prod.ext ?_ (by rw [inv_inv])⟩
  have key : toConv ((regular k H).act ((LaurentSeries.ofPowerSeriesAlgHom k R).comp x)
      (ArcGroup.toLoopGroup k H R (Points.ofAlgHom k H x)⁻¹)) = 1 := by
    rw [act_regular, map_inv, toLoopGroup_ofAlgHom, ← val_ofAlgHom, Units.mul_inv]
  rw [← key]

end Grassmannian

section Horizontal

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

/-- The base change `K → R((t))` is a horizontal section of `Spec K → Spec K` (with `d/dt`). -/
theorem baseChange_mem_horizontalSections :
    LaurentSeries.baseChangeAlgHom k R ∈
      horizontalSections k (LaurentSeries k) (AlgHom.id k _)
        (LaurentSeries.derivative k).toAddMonoidHom R := by
  refine ⟨AlgHom.comp_id _, fun v => ?_⟩
  ext n
  change ((LaurentSeries.derivative k v).map (algebraMap k R)).coeff n =
    (LaurentSeries.derivative R (v.map (algebraMap k R))).coeff n
  simp [HahnSeries.map_coeff]

/-- `Spec K` has exactly one horizontal section over itself at every `R`. -/
theorem eq_baseChange_of_mem_horizontalSections (φ : LaurentSeries k →ₐ[k] LaurentSeries R)
    (hφ : φ ∈ horizontalSections k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom R) :
    φ = LaurentSeries.baseChangeAlgHom k R :=
  (AlgHom.comp_id φ).symm.trans hφ.1

/-- With the zero connection, `Spec K → Spec K` has no horizontal section: `t ↦ t` is not flat. -/
theorem horizontalSections_zero_eq_empty [Nontrivial R] :
    horizontalSections k (LaurentSeries k) (AlgHom.id k _) 0 R = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun φ hφ => ?_
  have h1 : φ = LaurentSeries.baseChangeAlgHom k R := (AlgHom.comp_id φ).symm.trans hφ.1
  have h2 := hφ.2 (HahnSeries.single 1 1)
  rw [AddMonoidHom.zero_apply, map_zero, h1] at h2
  have h3 : LaurentSeries.baseChangeAlgHom k R (HahnSeries.single 1 1) =
      HahnSeries.single 1 1 := by
    ext n
    change ((HahnSeries.single (1 : ℤ) (1 : k)).map (algebraMap k R)).coeff n = _
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [h3, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single] at h2
  have h4 := congrArg (fun f : LaurentSeries R => f.coeff 0) h2
  simp at h4

/-- For `V = K` with `d/dt`, `F` is the point functor, so `A_K = k`: the natural families are the
constants. -/
theorem horizontalSectionsFunctions_self :
    horizontalSectionsFunctions k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom = ⊥ := by
  refine eq_bot_iff.2 fun f hf => Algebra.mem_bot.2 ?_
  have hself (R : Type u) [CommRing R] [Algebra k R] : LaurentSeries.baseChangeAlgHom k R ∈
      horizontalSections k (LaurentSeries k) (AlgHom.id k _)
        (LaurentSeries.derivative k).toAddMonoidHom R :=
    baseChange_mem_horizontalSections
  refine ⟨f (CommAlgCat.of k k) ⟨_, hself k⟩, funext fun R => funext fun φ => ?_⟩
  have e : φ = (horizontalSectionsFunctor k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom).map
        (CommAlgCat.ofHom (Algebra.ofId k R) : CommAlgCat.of k k ⟶ R) ⟨_, hself k⟩ :=
    Subtype.ext ((eq_baseChange_of_mem_horizontalSections _ φ.2).trans
      (eq_baseChange_of_mem_horizontalSections _ (Subtype.property _)).symm)
  rw [e, ← hf (CommAlgCat.of k k) R]
  rfl

/-- With the zero connection `F` is empty off the zero ring, so `A_K = O(∅) = 0`. -/
theorem horizontalSectionsFunctions_zero_subsingleton :
    Subsingleton (horizontalSectionsFunctions k (LaurentSeries k) (AlgHom.id k _) 0) := by
  refine ⟨fun f g => Subtype.ext (funext fun R => funext fun φ => ?_)⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · exact (Set.eq_empty_iff_forall_notMem.1 (horizontalSections_zero_eq_empty (k := k) (R := R))
      φ.1 φ.2).elim

/-- `F(ψ)` is base change along `ψ : S → S'`: for `V = K` with `d/dt` it sends the section
`K → S((t))` to the section `K → S'((t))`. -/
theorem horizontalSectionsFunctor_map_baseChange {S S' : CommAlgCat.{u} k} (ψ : S ⟶ S') :
    ((horizontalSectionsFunctor k (LaurentSeries k) (AlgHom.id k _)
      (LaurentSeries.derivative k).toAddMonoidHom).map ψ
        ⟨_, baseChange_mem_horizontalSections⟩).1 = LaurentSeries.baseChangeAlgHom k S' := by
  ext f n
  change ψ.hom ((f.map (algebraMap k S)).coeff n) = (f.map (algebraMap k S')).coeff n
  simp only [HahnSeries.map_coeff, AlgHom.commutes]

/-- Constant loops at `k`-points of `Y` are horizontal. -/
theorem const_mem_horizontalLoops {A : Type*} [CommRing A] [Algebra k A] (y : A →ₐ[k] k) :
    (Algebra.ofId k (LaurentSeries R)).comp y ∈ horizontalLoops k A R := by
  intro a
  simp only [AlgHom.comp_apply, Algebra.ofId_apply]
  generalize y a = c
  ext n
  simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_zero,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single, Ring.choose_one_right, Nat.cast_one]
  split_ifs with h <;> simp [h]

/-- Over a `ℚ`-algebra a `d/dt`-flat Laurent series is a constant. -/
theorem eq_C_of_derivative_eq_zero [Algebra ℚ R] {f : LaurentSeries R}
    (hf : LaurentSeries.derivative R f = 0) : f = HahnSeries.C (f.coeff 0) := by
  ext m
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs with hm
  · rw [hm]
  · have h := congrArg (fun g : LaurentSeries R => g.coeff (m - 1)) hf
    simp only [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff,
      HahnSeries.coeff_zero, Ring.choose_one_right, Nat.cast_one, sub_add_cancel] at h
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have : ((m : ℚ)⁻¹ * m) • f.coeff m = 0 := by
      rw [mul_smul]
      have : (m : ℚ) • f.coeff m = m • f.coeff m := by
        rw [← Int.cast_smul_eq_zsmul ℚ]
      rw [this, h, smul_zero]
    rwa [inv_mul_cancel₀ hm', one_smul] at this

/-- The classical `L∇(Y)` collapses to `Y`: over a `ℚ`-algebra `R` every horizontal loop
`A → R((t))` factors through the constants `R ⊆ R((t))`. -/
theorem exists_algHom_of_mem_horizontalLoops [Algebra ℚ R] {A : Type*} [CommRing A]
    [Algebra k A] (φ : A →ₐ[k] LaurentSeries R) (hφ : φ ∈ horizontalLoops k A R) :
    ∃ ψ : A →ₐ[k] R, ∀ a, φ a = HahnSeries.C (ψ a) := by
  have key a : φ a = HahnSeries.C ((φ a).coeff 0) := eq_C_of_derivative_eq_zero (hφ a)
  refine ⟨
    { toFun a := (φ a).coeff 0
      map_one' := by simp
      map_mul' a b := by
        rw [map_mul, key a, key b, ← map_mul, HahnSeries.C_apply, HahnSeries.coeff_single_same,
          HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.C_apply,
          HahnSeries.coeff_single_same]
      map_zero' := by simp
      map_add' a b := by simp
      commutes' c := by
        simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply] }, key⟩

variable (k) in
/-- The affine line `A¹ = Spec k[t]` with coordinate `t` and `∂ = d/dt`. -/
def lineCoordinate : CurveCoordinate k (Polynomial k) where
  coord := Polynomial.X
  deriv := Polynomial.derivative'
  deriv_coord := by simp
  eq_smul_deriv ξ := Polynomial.derivation_ext (by simp)

/-- The constant D-scheme `Y × A¹ → A¹` for `Y = Spec A`: the ring `A ⊗ k[t]` with the
connection `1 ⊗ d/dt`. -/
def constDScheme (A : Type u) [CommRing A] [Algebra k A] : DAlgCat (lineCoordinate k) where
  ring := CommRingCat.of (A ⊗[k] Polynomial k)
  structureMap := includeRight.toRingHom
  deriv := ((Polynomial.derivative' (R := k)).toLinearMap.lTensor A).toAddMonoidHom
  deriv_mul a b := by
    change (Polynomial.derivative' (R := k)).toLinearMap.lTensor A (a * b) =
      a * (Polynomial.derivative' (R := k)).toLinearMap.lTensor A b +
        b * (Polynomial.derivative' (R := k)).toLinearMap.lTensor A a
    induction a using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
    | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add]; ring
    | tmul a p =>
      induction b using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero, zero_mul, add_zero]
      | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add]; ring
      | tmul b q =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.tmul_add]
        rw [mul_comm b a]
  deriv_structureMap p := LinearMap.lTensor_tmul _ _ _ _

variable (R) in
/-- The origin of `A¹` at `R` with the Taylor coordinate `t ↦ X`. -/
def originCoordinate :
    FormalCoordinate (lineCoordinate k) R where
  point := Polynomial.aeval 0
  taylor := Polynomial.aeval PowerSeries.X
  taylor_deriv p := by
    have hC : ∀ a : k, PowerSeries.derivative R (algebraMap k (PowerSeries R) a) = 0 := fun a => by
      rw [PowerSeries.algebraMap_apply, PowerSeries.derivative_C]
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
    | monomial n a =>
      change Polynomial.aeval PowerSeries.X (Polynomial.derivative (Polynomial.monomial n a)) = _
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
        Derivation.leibniz, hC, smul_zero, add_zero, PowerSeries.derivative_pow,
        PowerSeries.derivative_X, map_mul, map_natCast, smul_eq_mul]
      ring
  constantCoeff_taylor := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
    · simp

variable (R) in
/-- `k[t] → R((t))`, the Taylor expansion `t ↦ t` at the origin followed by
`R⟦t⟧ ⊆ R((t))`. -/
abbrev originLoop : Polynomial k →ₐ[k] LaurentSeries R :=
  (LaurentSeries.ofPowerSeriesAlgHom k R).comp (Polynomial.aeval PowerSeries.X)

/-- Agreement with the library's horizontal loops of a D-scheme (GLC IV §5.5,
`DAlgCat.horizontalLoops`): for the constant D-scheme `(A ⊗ k[t], 1 ⊗ d/dt)` over `A¹`, at the
origin with the Taylor coordinate, its horizontal loops are `horizontalLoops k A R`, via
`φ ↦ (a ⊗ p ↦ φ(a) p(t))`. -/
theorem nonempty_horizontalLoops_equiv_dAlgCat (A : Type u) [CommRing A] [Algebra k A] :
    Nonempty (horizontalLoops k A R ≃
      (constDScheme (k := k) A).horizontalLoops (originCoordinate (k := k) R)) := by
  let D : A ⊗[k] Polynomial k →ₗ[k] A ⊗[k] Polynomial k :=
    (Polynomial.derivative' (R := k)).toLinearMap.lTensor A
  have hmul : ∀ f g : LaurentSeries R, LaurentSeries.derivative R (f * g) =
      f * LaurentSeries.derivative R g + g * LaurentSeries.derivative R f :=
    (originCoordinate (k := k) R).puncturedDisk.deriv_mul
  have hL : ∀ p : Polynomial k, LaurentSeries.derivative R (originLoop R p) =
      originLoop R (Polynomial.derivative' p) :=
    (originCoordinate (k := k) R).puncturedDisk.deriv_structureMap
  have key : ∀ φ : horizontalLoops k A R, ∀ b, productMap φ.1 (originLoop R) (D b) =
      LaurentSeries.derivative R (productMap φ.1 (originLoop R) b) := by
    intro φ b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add b b' hb hb' => rw [map_add, map_add, hb, hb', map_add, map_add]
    | tmul a p =>
      change productMap φ.1 (originLoop R) (a ⊗ₜ Polynomial.derivative' p) = _
      rw [productMap_apply_tmul, productMap_apply_tmul, hmul, φ.2 a, mul_zero, add_zero, hL]
  have hz : ∀ ψ : (constDScheme (k := k) A).ring →+*
      (originCoordinate (k := k) R).puncturedDisk.ring,
      ψ 0 = 0 := fun ψ => map_zero ψ
  have ha : ∀ ψ : (constDScheme (k := k) A).ring →+*
      (originCoordinate (k := k) R).puncturedDisk.ring,
      ∀ b b' : A ⊗[k] Polynomial k, ψ (b + b') = ψ b + ψ b' := fun ψ => map_add ψ
  have hm : ∀ ψ : (constDScheme (k := k) A).ring →+*
      (originCoordinate (k := k) R).puncturedDisk.ring,
      ∀ b b' : A ⊗[k] Polynomial k, ψ (b * b') = ψ b * ψ b' := fun ψ => map_mul ψ
  refine ⟨{ toFun := fun φ => ⟨(productMap φ.1 (originLoop R)).toRingHom, ?_, key φ⟩,
            invFun := fun ψ => ⟨{
                toRingHom := ψ.1.comp (includeLeftRingHom : A →+* A ⊗[k] Polynomial k)
                commutes' := fun c => ?_ }, fun a => ?_⟩,
            left_inv := fun φ => ?_, right_inv := fun ψ => ?_ }⟩
  · refine RingHom.ext fun p => ?_
    change productMap φ.1 (originLoop R) (1 ⊗ₜ p) = originLoop R p
    rw [productMap_apply_tmul, map_one, one_mul]
  · have h1 : ψ.1 (1 ⊗ₜ algebraMap k (Polynomial k) c) = originLoop R (algebraMap k _ c) :=
      RingHom.congr_fun ψ.2.1 _
    change ψ.1 (algebraMap k A c ⊗ₜ 1) = _
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply', h1,
      AlgHom.commutes]
  · have h : ψ.1 (D (a ⊗ₜ 1)) = LaurentSeries.derivative R (ψ.1 (a ⊗ₜ 1)) := ψ.2.2 (a ⊗ₜ 1)
    change LaurentSeries.derivative R (ψ.1 (a ⊗ₜ 1)) = 0
    rw [← h]
    change ψ.1 (a ⊗ₜ Polynomial.derivative' 1) = 0
    rw [Derivation.map_one_eq_zero, TensorProduct.tmul_zero]
    exact hz ψ.1
  · refine Subtype.ext (AlgHom.ext fun a => ?_)
    change productMap φ.1 (originLoop R) (a ⊗ₜ 1) = φ.1 a
    rw [productMap_apply_tmul, map_one, mul_one]
  · refine Subtype.ext (RingHom.ext fun b => ?_)
    have h1 : ∀ p, ψ.1 (1 ⊗ₜ p) = originLoop R p := fun p => RingHom.congr_fun ψ.2.1 p
    change productMap _ (originLoop R) b = ψ.1 b
    induction b using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact (hz ψ.1).symm
    | add b b' hb hb' => rw [map_add, hb, hb']; exact (ha ψ.1 b b').symm
    | tmul a p =>
      rw [productMap_apply_tmul, ← h1, show a ⊗ₜ[k] p = (a ⊗ₜ 1) * (1 ⊗ₜ p) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
      exact (hm ψ.1 _ _).symm

/-- Non-instance: the loop `T ↦ t` into `A¹` is not horizontal. -/
theorem aeval_t_not_mem_horizontalLoops [Nontrivial k] :
    Polynomial.aeval (HahnSeries.single 1 1 : LaurentSeries k) ∉
      horizontalLoops k (Polynomial k) k := by
  intro h
  have h1 := h Polynomial.X
  rw [Polynomial.aeval_X, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single] at h1
  simp at h1

end Horizontal

section BaseAffine

variable {k : Type u} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- For the trivial subgroup (`π = ε`), `G/1 = G`: every function is invariant. -/
theorem baseAffineSpaceRing_counit :
    baseAffineSpaceRing k H (Bialgebra.counitAlgHom k H) = ⊤ := by
  refine eq_top_iff.2 fun f _ => (AlgHom.mem_equalizer _ _ _).2 ?_
  have e : ∀ z : H ⊗[k] H, map (AlgHom.id k H) (Bialgebra.counitAlgHom k H) z =
      (Coalgebra.counit (R := k) (A := H)).lTensor H z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, e, Coalgebra.lTensor_counit_comul,
    includeLeft_apply]

/-- For `N = G` (`π = id`), `G/G = pt`: the invariant functions are the constants. -/
theorem mem_baseAffineSpaceRing_id {f : H} (hf : f ∈ baseAffineSpaceRing k H (AlgHom.id k H)) :
    f = algebraMap k H (Coalgebra.counit f) := by
  have h : Coalgebra.comul (R := k) f = f ⊗ₜ 1 := by
    have := (AlgHom.mem_equalizer _ _ _).1 hf
    simpa [Algebra.TensorProduct.map_id] using this
  have h2 := congrArg
    (fun z => TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H z)) h
  simp only [Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    one_smul] at h2
  rw [Algebra.algebraMap_eq_smul_one]
  exact h2

end BaseAffine

section Positive

variable {K : Type*} [Field K] (O : ValuationSubring K) (n : ℕ)

/-- The base point `O^n` lies in `Gr_x^+` (the component `m = 0`). -/
theorem one_mem_positiveGrassmannian :
    (QuotientGroup.mk 1 : GL (Fin n) K ⧸ Matrix.GeneralLinearGroup.integral O n) ∈
      Matrix.GeneralLinearGroup.positiveGrassmannian O n :=
  ⟨1, rfl, fun i j => by
    rw [Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem]⟩

/-- A scalar `ϖ ∈ O`, `ϖ ≠ 0`, lies in `Gr_x^+` (for `ϖ` a uniformizer, `m = n`). -/
theorem scalar_mem_positiveGrassmannian (ϖ : K) (h0 : ϖ ≠ 0) (hϖ : ϖ ∈ O) :
    QuotientGroup.mk (Units.map (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toMonoidHom
      (Units.mk0 ϖ h0)) ∈ Matrix.GeneralLinearGroup.positiveGrassmannian O n :=
  ⟨_, rfl, fun i j => by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [hϖ, O.zero_mem]⟩

/-- For a non-unit `ϖ ∈ O` and `n ≥ 1`, the scalar `ϖ⁻¹` is not in `Gr_x^+`. -/
theorem scalar_inv_not_mem_positiveGrassmannian (ϖ : K) (h0 : ϖ ≠ 0) (hu : ϖ⁻¹ ∉ O)
    (hn : 0 < n) :
    QuotientGroup.mk (Units.map (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toMonoidHom
      (Units.mk0 ϖ⁻¹ (inv_ne_zero h0))) ∉ Matrix.GeneralLinearGroup.positiveGrassmannian O n := by
  rintro ⟨g, hg, hint⟩
  rw [QuotientGroup.eq] at hg
  obtain ⟨h, hh⟩ := hg
  set s := Units.map (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toMonoidHom
      (Units.mk0 ϖ⁻¹ (inv_ne_zero h0))
  have hs : s = g * (g⁻¹ * s) := by group
  have e : s.val ⟨0, hn⟩ ⟨0, hn⟩ = ∑ j, g.val ⟨0, hn⟩ j * (g⁻¹ * s).val j ⟨0, hn⟩ := by
    rw [← Matrix.mul_apply, ← Units.val_mul, ← hs]
  have hs0 : s.val ⟨0, hn⟩ ⟨0, hn⟩ = ϖ⁻¹ := by
    simp only [s, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0,
      Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  apply hu
  rw [← hs0, e]
  refine O.toSubring.sum_mem fun j _ => O.mul_mem _ _ (hint _ _) ?_
  rw [← hh]
  exact (h.val _ _).2

/-- For the trivial valuation (`O = K`) every lattice is positive: `Gr_x^+ = Gr_x`. -/
theorem positiveGrassmannian_top :
    Matrix.GeneralLinearGroup.positiveGrassmannian (⊤ : ValuationSubring K) n = Set.univ :=
  Set.eq_univ_of_forall fun L => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective L
    exact ⟨g, rfl, fun _ _ => ValuationSubring.mem_top _⟩

/-- The base point `O^n` lies in the component `v(det g) = 1` (additively, `m = 0`). -/
theorem one_mem_positiveGrassmannianComponent :
    (QuotientGroup.mk 1 : GL (Fin n) K ⧸ Matrix.GeneralLinearGroup.integral O n) ∈
      Matrix.GeneralLinearGroup.positiveGrassmannianComponent O n 1 :=
  ⟨1, rfl, fun i j => by
    rw [Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [O.one_mem, O.zero_mem], by rw [Units.val_one, Matrix.det_one, map_one]⟩

/-- The base point `O^n` lies in the component of index `m` only for `m = 1` (the source's
`Gr_x^{0,+}`): an integral representative of the base coset lies in `GL_n(O)`. -/
theorem one_mem_positiveGrassmannianComponent_iff (m : O.ValueGroup) :
    (QuotientGroup.mk 1 : GL (Fin n) K ⧸ Matrix.GeneralLinearGroup.integral O n) ∈
      Matrix.GeneralLinearGroup.positiveGrassmannianComponent O n m ↔ m = 1 := by
  refine ⟨fun ⟨g, hg, _, hm⟩ => ?_, fun h => h ▸ one_mem_positiveGrassmannianComponent O n⟩
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul] at hg
  obtain ⟨h, rfl⟩ := hg
  rw [← hm]
  have e : (Matrix.GeneralLinearGroup.map (n := Fin n) O.subtype h).val.det =
      ((Matrix.GeneralLinearGroup.det h : Oˣ) : O) :=
    (RingHom.map_det O.subtype _).symm
  rw [e, O.valuation_unit]

/-- The scalar `ϖ ∈ O`, `ϖ ≠ 0`, lies in the component of index `v(ϖ)^n` (for a uniformizer, the
source's `Gr_x^{n,+}`): this fixes the index as `v(det g)`, not its inverse. -/
theorem scalar_mem_positiveGrassmannianComponent (ϖ : K) (h0 : ϖ ≠ 0) (hϖ : ϖ ∈ O) :
    QuotientGroup.mk (Units.map (Matrix.scalar (Fin n) : K →+* Matrix (Fin n) (Fin n) K).toMonoidHom
      (Units.mk0 ϖ h0)) ∈
        Matrix.GeneralLinearGroup.positiveGrassmannianComponent O n (O.valuation ϖ ^ n) :=
  ⟨_, rfl, fun i j => by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    split_ifs
    exacts [hϖ, O.zero_mem], by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Units.val_mk0,
      Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, map_pow]⟩

end Positive

section PModule

/-- Over the empty prestack there is exactly one `F^p`-object. -/
theorem pModule_empty_unique (F : AffineScheme.{u}ᵒᵖ ⥤ Cat.{v, w}) :
    Nonempty (Unique (PModule F ((Functor.const AffineScheme.{u}ᵒᵖ).obj PEmpty.{u + 1}))) := by
  refine ⟨{ default := ⟨fun _ y => PEmpty.elim y, fun _ y => PEmpty.elim y,
    fun _ _ y => PEmpty.elim y⟩, uniq := ?_ }⟩
  rintro ⟨o, i, c⟩
  obtain rfl : o = fun _ y => PEmpty.elim y := funext fun _ => funext fun y => PEmpty.elim y
  obtain rfl : @i = fun {_ _} _ y => PEmpty.elim y := by
    funext _ _ _ y
    exact PEmpty.elim y
  rfl

/-- Over the empty prestack there is exactly one morphism between any two `F^p`-objects. -/
theorem pModule_empty_hom_subsingleton (F : AffineScheme.{u}ᵒᵖ ⥤ Cat.{v, w})
    (M N : PModule F ((Functor.const AffineScheme.{u}ᵒᵖ).obj PEmpty.{u + 1})) :
    Subsingleton (M ⟶ N) :=
  ⟨fun _ _ => PModule.Hom.ext (funext fun _ => funext fun y => PEmpty.elim y)⟩

/-- For a constant fibred category over the point, the cocycle condition at `𝟙 ∘ 𝟙` says the
transition along `𝟙 ≫ 𝟙` is the square of the transition along `𝟙`. -/
theorem pModule_const_cocycle (C : Type w) [Category.{v} C]
    (M : PModule ((Functor.const AffineScheme.{u}ᵒᵖ).obj (Cat.of C))
      ((Functor.const AffineScheme.{u}ᵒᵖ).obj PUnit.{u + 1})) (S : AffineScheme.{u}) :
    (M.iso (𝟙 S ≫ 𝟙 S) PUnit.unit).hom =
      (M.iso (𝟙 S) PUnit.unit).hom ≫ (M.iso (𝟙 S) PUnit.unit).hom := by
  rw [M.cocycle]
  change 𝟙 _ ≫ (M.iso (𝟙 S) PUnit.unit).hom ≫ (M.iso (𝟙 S) PUnit.unit).hom ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- The cocycle condition and invertibility force the transition along the identity to be the
identity: `φ_{𝟙} = eqToHom`. -/
theorem pModule_iso_id_hom {F : AffineScheme.{u}ᵒᵖ ⥤ Cat.{v, w}}
    {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u} (M : PModule F Y) (S : AffineScheme.{u})
    (y : Y.obj (op S)) :
    (M.iso (𝟙 S) y).hom = eqToHom (by rw [op_id, F.map_id, Functor.map_id_apply]; rfl) := by
  have c := M.cocycle (𝟙 S) (𝟙 S) y
  have t1 : ∀ (f f' : S ⟶ S) (h : f = f'), (M.iso f y).hom =
      eqToHom (by rw [h]) ≫ (M.iso f' y).hom ≫ eqToHom (by rw [h]) := by
    rintro f _ rfl
    simp
  have t2 : ∀ (y' : Y.obj (op S)) (h : Y.map (𝟙 S).op y = y'),
      (M.iso (𝟙 S) (Y.map (𝟙 S).op y)).hom =
        eqToHom (by rw [h]) ≫ (M.iso (𝟙 S) y').hom ≫ eqToHom (by rw [h]) := by
    rintro _ rfl
    simp
  have t3 :=
    Functor.congr_hom (congrArg Cat.Hom.toFunctor (F.map_id (op S))) (M.iso (𝟙 S) y).hom
  rw [t1 _ _ (Category.comp_id _), t2 y (Functor.map_id_apply Y (op S) y)] at c
  erw [t3] at c
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Cat.Hom.id_toFunctor,
    Functor.id_map] at c
  rw [cancel_epi] at c
  rw [cancel_epi] at c
  replace c := c.symm
  rw [eqToHom_comp_iff, comp_eqToHom_iff] at c
  rw [c]
  simp

end PModule

section Scaling

open LaurentPolynomial

/-- The coaction `ℚ[X] → ℚ[X] ⊗ ℚ[T, T⁻¹]`, `X ↦ X ⊗ T`, dual to `A¹ × G_m → A¹`,
`(x, t) ↦ xt`. -/
def scalingCoact : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ ⊗[ℚ] ℚ[T;T⁻¹] :=
  Polynomial.aeval (Polynomial.X ⊗ₜ T 1)

/-- The scaling action of the multiplicative group `G_m = Spec ℚ[T, T⁻¹]` on the affine line
`A¹ = Spec ℚ[X]`, `x·t = xt`: the coaction `X ↦ X ⊗ T`. -/
def scalingAction : RightCoaction ℚ ℚ[T;T⁻¹] (Polynomial ℚ) where
  coact := scalingCoact
  coassoc := by
    apply Polynomial.algHom_ext
    simp [scalingCoact, Bialgebra.comulAlgHom_apply, comul_T]
  counit := by
    apply Polynomial.algHom_ext
    simp [scalingCoact, Bialgebra.counitAlgHom_apply, counit_T]

end Scaling

section FreeModules

/-- The finite free modules `R^n` over a commutative ring `R`, with `R`-matrices as maps: the
objects are the ranks `n`, and a map `R^n → R^m` is an `m × n` matrix. -/
structure FreeMod (R : CommRingCat.{0}) : Type where
  /-- The rank `n` of `R^n`. -/
  rank : ℕ

instance (R : CommRingCat.{0}) : Category.{0} (FreeMod R) where
  Hom M N := Matrix (Fin N.rank) (Fin M.rank) R
  id M := (1 : Matrix (Fin M.rank) (Fin M.rank) R)
  comp {M N P} f g :=
    (show Matrix (Fin P.rank) (Fin N.rank) R from g) *
      (show Matrix (Fin N.rank) (Fin M.rank) R from f)
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Extension of scalars `R' ⊗_R -` along `φ : R → R'` on finite free modules: `R^n ↦ R'^n`,
a matrix is mapped entrywise. -/
def FreeMod.pullback {R R' : CommRingCat.{0}} (φ : R ⟶ R') : FreeMod R ⥤ FreeMod R' where
  obj M := ⟨M.rank⟩
  map {M N} f := (f : Matrix (Fin N.rank) (Fin M.rank) R).map φ.hom
  map_id _ := Matrix.map_one _ (map_zero φ.hom) (map_one φ.hom)
  map_comp {M N P} f g :=
    Matrix.map_mul (L := show Matrix (Fin P.rank) (Fin N.rank) R from g)
      (M := show Matrix (Fin N.rank) (Fin M.rank) R from f)

/-- Finite free modules with extension of scalars, as a strict functor `CommRingCat ⥤ Cat`. -/
def freeModFunctor : CommRingCat.{0} ⥤ Cat.{0, 0} where
  obj R := Cat.of (FreeMod R)
  map φ := (FreeMod.pullback φ).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The fibred category of finite free `O`-modules over affine schemes,
`S ↦ {Γ(S, O)^n}`, with strict pullback. -/
def freeModules : AffineScheme.{0}ᵒᵖ ⥤ Cat.{0, 0} :=
  AffineScheme.Γ ⋙ freeModFunctor

/-- The affine line `A¹_ℤ` as a prestack: `S ↦ Γ(S, O)`. -/
def affineLine : AffineScheme.{0}ᵒᵖ ⥤ Type :=
  AffineScheme.Γ ⋙ forget CommRingCat

/-- The rank-one free module `Γ(S, O)^1 = O_S`, as an object of `freeModules` at `S`. -/
def unitFreeModule (S : AffineScheme.{0}) : freeModules.obj (op S) :=
  (⟨1⟩ : FreeMod (AffineScheme.Γ.obj (op S)))

/-- Pullback of the rank-one free module is the rank-one free module: `f^* O_S = O_{S'}`. -/
theorem pullback_unitFreeModule {S S' : AffineScheme.{0}} (f : S' ⟶ S) :
    (freeModules.map f.op).toFunctor.obj (unitFreeModule S) = unitFreeModule S' :=
  rfl

/-- The structure sheaf `O` of the affine line `A¹_ℤ`, as an `O^p`-module for finite free
modules: `M_y = Γ(S, O)^1` at every `y ∈ A¹(S)`, with the identity transition maps. -/
def structureSheafAffineLine : PModule freeModules affineLine where
  obj S _ := unitFreeModule S
  iso f _ := eqToIso (pullback_unitFreeModule f)
  cocycle _ _ _ := by
    simp only [eqToIso.hom, eqToHom_map, eqToHom_trans]

/-- The endomorphism `t· : O → O` of the structure sheaf of the affine line `A¹_ℤ` (an
`O^p`-module for finite free modules): at `y ∈ A¹(S) = Γ(S, O)` the map `O_S → O_S` is
multiplication by `y`, the `1 × 1` matrix `(y)`; it is compatible with pullback because
`Γ(f)` sends `y` to `f^* y`. -/
def coordinateMultiplication :
    PModule.Hom structureSheafAffineLine structureSheafAffineLine where
  app S y := (Matrix.of fun _ _ => y : Matrix (Fin 1) (Fin 1) (AffineScheme.Γ.obj (op S)))
  comm _ _ := by
    simp only [structureSheafAffineLine, eqToIso.hom]
    erw [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl

/-- At the point `y = 0` the map `t·` is zero, so `t·` is not the identity of `O` as soon as some
`Γ(S, O)` is a nonzero ring. -/
theorem coordinateMultiplication_app_zero (S : AffineScheme.{0}) :
    coordinateMultiplication.app S (0 : AffineScheme.Γ.obj (op S)) =
      (0 : Matrix (Fin 1) (Fin 1) (AffineScheme.Γ.obj (op S))) :=
  Matrix.ext fun _ _ => rfl

/-- `t·` is not the identity of `O`: at `S = Spec ℤ` and `y = 0` it is `0 ≠ 1`. -/
theorem coordinateMultiplication_ne_id :
    coordinateMultiplication ≠ 𝟙 structureSheafAffineLine := by
  intro h
  let S : AffineScheme.{0} := AffineScheme.Spec.obj (op (CommRingCat.of ℤ))
  have : Nontrivial (AffineScheme.Γ.obj (op S)) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℤ)).commRingCatIsoToRingEquiv.nontrivial
  have h1 := congrArg (fun a : PModule.Hom structureSheafAffineLine structureSheafAffineLine =>
    (a.app S (0 : AffineScheme.Γ.obj (op S)) :
      Matrix (Fin 1) (Fin 1) (AffineScheme.Γ.obj (op S))) (0 : Fin 1) (0 : Fin 1)) h
  exact zero_ne_one h1

/-- The free module `Γ(S, O)^n`, as an object of `freeModules` at `S`. -/
def freeModule (S : AffineScheme.{0}) (n : ℕ) : freeModules.obj (op S) :=
  (⟨n⟩ : FreeMod (AffineScheme.Γ.obj (op S)))

/-- Pullback of `Γ(S, O)^n` is `Γ(S', O)^n` (the constant prestack `ℕ` does not move `n`). -/
theorem pullback_freeModule {S S' : AffineScheme.{0}} (f : S' ⟶ S) (n : ℕ) :
    (freeModules.map f.op).toFunctor.obj (freeModule S n) =
      freeModule S' (((Functor.const AffineScheme.{0}ᵒᵖ).obj ℕ).map f.op n) :=
  rfl

/-- The `O^p`-module on the constant prestack `ℕ` whose fibre over the point `n` is the free
module of rank `n`: `M_n = Γ(S, O)^n`, with the (strict) identity transitions. -/
def rankFamily : PModule freeModules ((Functor.const AffineScheme.{0}ᵒᵖ).obj ℕ) where
  obj S n := freeModule S n
  iso f n := eqToIso (pullback_freeModule f n)
  cocycle _ _ _ := by
    simp only [eqToIso.hom, eqToHom_map, eqToHom_trans]

end FreeModules

end LoopSpaceSanity
