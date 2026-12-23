import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.Lemmas.FiniteGauge.CircleCoalgebra
import Canon.Lemmas.FiniteGauge.CocycleLineBundle
import Canon.Lemmas.FiniteGauge.WeightedMatrixCoalgebra
import Canon.Lemmas.ModuleCat.SimplePi
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.Spectrum.Maximal.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Coalgebra Groupoid
open scoped TensorProduct

noncomputable section

namespace CoalgebraSanity

/-- The trivial line bundle `L_f = ℂ` over the morphisms of `N`, glued by multiplication. -/
def trivialLineBundle (N : Type) [Groupoid.{0} N] :
    Groupoid.MultiplicativeLineBundle.{0, 0, 0} N where
  line _ := ⟨ℂ, Module.finrank_self ℂ⟩
  mul _ := TensorProduct.lid ℂ ℂ
  norm_mul _ a b := by
    change ‖TensorProduct.lid ℂ ℂ (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖
    rw [TensorProduct.lid_tmul, smul_eq_mul, norm_mul]
  mul_assoc _ _ _ _ a b c := by
    change TensorProduct.lid ℂ ℂ (TensorProduct.lid ℂ ℂ (a ⊗ₜ b) ⊗ₜ c) =
      TensorProduct.lid ℂ ℂ (a ⊗ₜ TensorProduct.lid ℂ ℂ (b ⊗ₜ c))
    simp only [TensorProduct.lid_tmul, smul_eq_mul, mul_assoc]
  unit _ := (1 : ℂ)
  mul_unit_left _ a := by
    change TensorProduct.lid ℂ ℂ ((1 : ℂ) ⊗ₜ a) = a
    rw [TensorProduct.lid_tmul, one_smul]
  mul_unit_right _ a := by
    change TensorProduct.lid ℂ ℂ (a ⊗ₜ (1 : ℂ)) = a
    rw [TensorProduct.lid_tmul, smul_eq_mul, mul_one]

/-- The holonomy pairs `⟨x, g⟩` (the morphism `g : x ⟶ gxg⁻¹`) parametrize the morphisms
of `ConjGroupoid Γ`. -/
def conjGroupoidHomEquiv (Γ : Type) [Group Γ] : (Σ X Y : ConjGroupoid Γ, X ⟶ Y) ≃ Γ × Γ where
  toFun f := (f.1.2, ConjAct.ofConjAct f.2.2.1)
  invFun p := ⟨⟨(), p.1⟩, ⟨(), ConjAct.toConjAct p.2 • p.1⟩, ⟨ConjAct.toConjAct p.2, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨⟨⟩, x⟩, ⟨⟨⟩, y⟩, ⟨g, hg⟩⟩
    change ConjAct Γ at g
    change @HSMul.hSMul (ConjAct Γ) Γ Γ _ g x = y at hg
    subst hg
    rfl
  right_inv _ := rfl

/-- `SingleObj Unit` has one object. -/
instance instFintypeSingleObjUnit : Fintype (SingleObj Unit) := inferInstanceAs (Fintype Unit)

/-- `SingleObj Unit` has one morphism. -/
instance instFintypeHomSingleObjUnit (X Y : SingleObj Unit) : Fintype (X ⟶ Y) :=
  inferInstanceAs (Fintype Unit)

/-- `SingleObj Unit` has decidable equality of objects. -/
instance instDecidableEqSingleObjUnit : DecidableEq (SingleObj Unit) :=
  inferInstanceAs (DecidableEq Unit)

/-- `SingleObj Unit` has decidable equality of morphisms. -/
instance instDecidableEqHomSingleObjUnit (X Y : SingleObj Unit) : DecidableEq (X ⟶ Y) :=
  inferInstanceAs (DecidableEq Unit)

/-- Characterisation (counit law, easiest instance): `(ε ⊗ 1)(Δa)(𝟙_X, g) = a(g)` for the trivial
line bundle. Catches a sign or scale on `Δ`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_comul_trivialLineBundle {N : Type} [Groupoid.{0} N] {X Y : N} (g : X ⟶ Y)
    (a : (trivialLineBundle N).Sections) :
    TensorProduct.lid ℂ _ (TensorProduct.map (innerₛₗ ℂ ((trivialLineBundle N).unit X))
      LinearMap.id ((trivialLineBundle N).comul (𝟙 X) g a)) = a ⟨X, Y, g⟩ := by
  have h : (a ⟨X, Y, 𝟙 X ≫ g⟩ : ℂ) = (a ⟨X, Y, g⟩ : ℂ) := by rw [Category.id_comp]
  change TensorProduct.lid ℂ ℂ (TensorProduct.map (innerₛₗ ℂ (1 : ℂ)) LinearMap.id
    ((TensorProduct.lid ℂ ℂ).symm (@id ℂ (a ⟨X, Y, 𝟙 X ≫ g⟩)))) = @id ℂ (a ⟨X, Y, g⟩)
  rw [TensorProduct.lid_symm_apply, TensorProduct.map_tmul, TensorProduct.lid_tmul]
  simp [h]

/-- Test (FQ (3.29)): `ε(a) = Σ_x a⟨x, e⟩` for the trivial line bundle, unweighted. Catches
weighting by `1/#Aut X`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_trivialLineBundle {N : Type} [Groupoid.{0} N] [Fintype N]
    (a : (trivialLineBundle N).Sections) :
    (trivialLineBundle N).counit a = ∑ X : N, @id ℂ (a ⟨X, X, 𝟙 X⟩) := by
  rw [MultiplicativeLineBundle.counit, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  change inner ℂ (1 : ℂ) (@id ℂ (a ⟨X, X, 𝟙 X⟩)) = @id ℂ (a ⟨X, X, 𝟙 X⟩)
  simp [RCLike.inner_apply]

/-- Test (FQ (3.28)): on the trivial line bundle `ā(f) = conj a(f⁻¹)`, the line `L_{f⁻¹}` being
identified with `L̄_f` by `⟨v, w⟩ = ⟨1, wb⟩`. Catches a scale on `lineConj`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_trivialLineBundle {N : Type} [Groupoid.{0} N] (a : (trivialLineBundle N).Sections)
    {X Y : N} (f : X ⟶ Y) :
    @id ℂ ((trivialLineBundle N).conj a ⟨X, Y, f⟩) =
      star (@id ℂ (a ⟨Y, X, Groupoid.inv f⟩)) := by
  set b : (trivialLineBundle N).line (Groupoid.inv f) := a ⟨Y, X, Groupoid.inv f⟩
  change @id ℂ ((trivialLineBundle N).lineConj f b) = star (@id ℂ b)
  have : FiniteDimensional ℂ ((trivialLineBundle N).line f) :=
    Module.finite_of_finrank_eq_succ ((trivialLineBundle N).line f).finrank_eq_one
  have : CompleteSpace ((trivialLineBundle N).line f) := FiniteDimensional.complete ℂ _
  have key : inner ℂ (@id ℂ ((trivialLineBundle N).lineConj f b)) (1 : ℂ) = @id ℂ b := by
    refine (InnerProductSpace.toDual_symm_apply (𝕜 := ℂ)
      (E := (trivialLineBundle N).line f) (x := @id ((trivialLineBundle N).line f) (1 : ℂ))
      (y := LinearMap.toContinuousLinearMap (((TensorProduct.mk ℂ _ _).compr₂
        (innerₛₗ ℂ ((trivialLineBundle N).unit X) ∘ₗ
          ((trivialLineBundle N).mul (Groupoid.comp_inv f)).toLinearMap)).flip b))).trans ?_
    change inner ℂ (1 : ℂ) (TensorProduct.lid ℂ ℂ ((1 : ℂ) ⊗ₜ (@id ℂ b))) = @id ℂ b
    simp [RCLike.inner_apply]
  rw [RCLike.inner_apply, one_mul] at key
  rw [← key, Complex.star_def, Complex.conj_conj]

/-- Characterisation (involution): `ā̄ = a` on the trivial line bundle. Catches a scale on
`lineConj`, which is squared here.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_conj_trivialLineBundle {N : Type} [Groupoid.{0} N]
    (a : (trivialLineBundle N).Sections) :
    (trivialLineBundle N).conj ((trivialLineBundle N).conj a) = a := by
  funext ⟨X, Y, f⟩
  have h := conj_trivialLineBundle ((trivialLineBundle N).conj a) f
  rw [conj_trivialLineBundle a (Groupoid.inv f), star_star] at h
  have hinv : Groupoid.inv (Groupoid.inv f) = f := by
    rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_inv]
  rw [hinv] at h
  exact h

/-- Test (FQ (3.29), trivial bundle): `Δa(f, g) = 1 ⊗ a(f ≫ g)`, the component read through
`L_f ⊗ L_g ≅ L_{f ≫ g}`. Catches a sign or scale on `Δ`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comul_trivialLineBundle {N : Type} [Groupoid.{0} N] {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : (trivialLineBundle N).Sections) :
    (trivialLineBundle N).comul f g a =
      (TensorProduct.lid ℂ ℂ).symm (@id ℂ (a ⟨X, Z, f ≫ g⟩)) :=
  rfl

/-- `proj ⊗ proj` undoes `single ⊗ single` at the same pair of indices. -/
theorem map_proj_map_single {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {M : ι → Type}
    {M' : κ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ j, AddCommGroup (M' j)]
    [∀ j, Module ℂ (M' j)] (i : ι) (j : κ) (t : M i ⊗[ℂ] M' j) :
    TensorProduct.map (LinearMap.proj (φ := M) i) (LinearMap.proj (φ := M') j)
      (TensorProduct.map (LinearMap.single ℂ M i) (LinearMap.single ℂ M' j) t) = t := by
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp,
    LinearMap.proj_comp_single_same, LinearMap.proj_comp_single_same, TensorProduct.map_id,
    LinearMap.id_apply]

/-- `proj ⊗ proj` kills `single ⊗ single` unless both indices agree. -/
theorem map_proj_map_single_of_ne {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {M : ι → Type}
    {M' : κ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ j, AddCommGroup (M' j)]
    [∀ j, Module ℂ (M' j)] {i i' : ι} {j j' : κ} (h : i' ≠ i ∨ j' ≠ j) (t : M i' ⊗[ℂ] M' j') :
    TensorProduct.map (LinearMap.proj (φ := M) i) (LinearMap.proj (φ := M') j)
      (TensorProduct.map (LinearMap.single ℂ M i') (LinearMap.single ℂ M' j') t) = 0 := by
  rw [← LinearMap.comp_apply (TensorProduct.map _ _), ← TensorProduct.map_comp]
  rcases h with h | h
  · rw [LinearMap.proj_comp_single_ne ℂ M i i' h.symm, TensorProduct.map_zero_left,
      LinearMap.zero_apply]
  · rw [LinearMap.proj_comp_single_ne ℂ M' j j' h.symm, TensorProduct.map_zero_right,
      LinearMap.zero_apply]

/-- Characterisation (FQ (3.29)): the `L_f ⊗ L_g` summand of the total `Δa` is the component
`Δa(f, g)`, in this order. Catches the two factors of each summand swapped.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_proj {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : K.Sections) :
    TensorProduct.map (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨Y, Z, g⟩ : Σ X Y : N, X ⟶ Y)) (K.comulTotal a) = K.comul f g a := by
  rw [MultiplicativeLineBundle.comulTotal, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_single ⟨X, Y, Z, (f, g)⟩]
  · exact map_proj_map_single _ _ _
  · rintro ⟨X', Y', Z', f', g'⟩ _ hp
    refine map_proj_map_single_of_ne ?_ _
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    apply hp
    cases h1
    cases h2
    rfl
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Characterisation (FQ footnote 17, extension by zero): the `L_f ⊗ L_g` summand of the total
`Δa` vanishes when `f : X ⟶ Y`, `g : Y' ⟶ Z` and `Y ≠ Y'`. Catches a coproduct without this vanishing.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_proj_of_ne {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) {X Y Y' Z : N} (f : X ⟶ Y) (g : Y' ⟶ Z)
    (hY : Y ≠ Y') (a : K.Sections) :
    TensorProduct.map (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨Y', Z, g⟩ : Σ X Y : N, X ⟶ Y)) (K.comulTotal a) = 0 := by
  rw [MultiplicativeLineBundle.comulTotal, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero ?_
  rintro ⟨X₁, Y₁, Z₁, f₁, g₁⟩ _
  refine map_proj_map_single_of_ne ?_ _
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  exact hY ((congrArg (fun s : Σ X Y : N, X ⟶ Y => s.2.1) h1).symm.trans
    (congrArg Sigma.fst h2))

/-- Characterisation (counting measure): the inner product of `L2Sections` is the unweighted
`⟪a, b⟫ = Σ_f ⟪a(f), b(f)⟫`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_L2Sections {N : Type} [Groupoid.{0} N] [Fintype N]
    [∀ X Y : N, Fintype (X ⟶ Y)] (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N)
    (a b : K.L2Sections) :
    inner ℂ a b = ∑ f, inner ℂ (a f) (b f) :=
  PiLp.inner_apply a b

/-- Test (counting measure): a section supported on one morphism has the norm of its value,
with no weight `1/#Aut`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem norm_single_L2Sections {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) (f : Σ X Y : N, X ⟶ Y) (v : K.line f.2.2) :
    ‖(WithLp.linearEquiv 2 ℂ K.Sections).symm (Pi.single f v)‖ = ‖v‖ :=
  PiLp.norm_single 2 (fun f : Σ X Y : N, X ⟶ Y => K.line f.2.2) f v

/-- Characterisation: `δ_⟨x,g⟩ δ_⟨y,g⟩ = δ_⟨xy,g⟩` (convolution in `x`, in this order). Catches
the opposite order `x₂x₁ = x`.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem untwistedMul_single {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (x y g : Γ) :
    DijkgraafWitten.untwistedMul Γ (Pi.single (x, g) 1 ⊗ₜ Pi.single (y, g) 1) =
      Pi.single (x * y, g) 1 := by
  ext ⟨z, h⟩
  simp only [DijkgraafWitten.untwistedMul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hh : h = g <;> by_cases hz : z = x * y <;>
      simp [hh, hz, inv_mul_eq_iff_eq_mul]
  · intro x' _ hx'
    simp [Pi.single_apply, hx']
  · simp

/-- Characterisation: `δ_⟨x,g⟩ δ_⟨y,h⟩ = 0` for `g ≠ h` (the second coordinate is held fixed).
Catches a product that also convolves in the second coordinate.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem untwistedMul_single_ne {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (x y : Γ)
    {g h : Γ} (hgh : g ≠ h) :
    DijkgraafWitten.untwistedMul Γ (Pi.single (x, g) 1 ⊗ₜ Pi.single (y, h) 1) = 0 := by
  ext ⟨z, k⟩
  simp only [DijkgraafWitten.untwistedMul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
    Pi.zero_apply]
  refine Finset.sum_eq_zero fun x' _ => ?_
  by_cases hk : k = g
  · subst hk
    simp [Pi.single_apply, hgh]
  · simp [Pi.single_apply, hk]

/-- Test (FQ (3.29), untwisted): `ε(δ_⟨x,g⟩) = 1` if `g = e` and `0` otherwise. Catches a counit
summing over the other coordinate.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem untwistedCounit_single {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (x g : Γ) :
    DijkgraafWitten.untwistedCounit Γ (Pi.single (x, g) 1) = if g = 1 then 1 else 0 := by
  simp only [DijkgraafWitten.untwistedCounit, LinearMap.sum_apply, LinearMap.proj_apply,
    Pi.single_apply, Prod.mk.injEq]
  by_cases hg : g = 1
  · subst hg
    simp
  · have hg' : ¬ (1 : Γ) = g := fun h => hg h.symm
    simp [hg, hg']

/-- Characterisation (counit law of the untwisted `A`): `(ε ⊗ 1) Δ a = a`. Catches a coproduct
composing the holonomy pairs in the other order.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem untwistedCounit_rTensor_comul {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (a : Γ × Γ → ℂ) :
    TensorProduct.lid ℂ _ ((DijkgraafWitten.untwistedCounit Γ).rTensor _
      (DijkgraafWitten.untwistedComul Γ a)) = a := by
  set G : Γ × Γ → Γ × Γ → ℂ := fun q p => (PrincipalBundle.holonomyPairComp Γ p q).elim 0 a
    with hGdef
  have hG : (LinearMap.pi fun q => LinearMap.pi fun p =>
      (PrincipalBundle.holonomyPairComp Γ p q).elim 0 fun r =>
        (LinearMap.proj r : (Γ × Γ → ℂ) →ₗ[ℂ] ℂ)) a = G := by
    funext q p
    simp only [LinearMap.pi_apply, G]
    cases PrincipalBundle.holonomyPairComp Γ p q <;> rfl
  have hΔ : DijkgraafWitten.untwistedComul Γ a = ∑ q, G q ⊗ₜ Pi.single q 1 := by
    rw [DijkgraafWitten.untwistedComul, LinearMap.comp_apply, hG, ← Finset.univ_sum_single G,
      map_sum]
    simp only [LinearEquiv.coe_coe, TensorProduct.piScalarRight_symm_single,
      Finset.univ_sum_single]
  have hε : ∀ q, DijkgraafWitten.untwistedCounit Γ (G q) = a q := by
    intro q
    simp only [DijkgraafWitten.untwistedCounit, LinearMap.sum_apply, LinearMap.proj_apply, G,
      PrincipalBundle.holonomyPairComp, one_mul, inv_one, mul_one]
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [hΔ, map_sum, map_sum]
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hε]
  ext p
  simp [Finset.sum_apply, Pi.single_apply]

/-- Characterisation (FQ (3.29), untwisted): `Δδ_r = Σ δ_p ⊗ δ_q` over the pairs `(p, q)` whose
composite `holonomyPairComp p q` is defined and equals `r`, and nothing else. Catches a coproduct
composing the holonomy pairs in the other order.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem untwistedComul_single {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] (r : Γ × Γ) :
    DijkgraafWitten.untwistedComul Γ (Pi.single r 1) =
      ∑ p : Γ × Γ, ∑ q : Γ × Γ, if PrincipalBundle.holonomyPairComp Γ p q = some r then
        Pi.single p (1 : ℂ) ⊗ₜ[ℂ] Pi.single q (1 : ℂ) else 0 := by
  apply (TensorProduct.piScalarRight ℂ ℂ (Γ × Γ → ℂ) (Γ × Γ)).injective
  rw [DijkgraafWitten.untwistedComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, map_sum]
  funext q' p'
  simp only [map_sum, apply_ite (TensorProduct.piScalarRightHom ℂ ℂ (Γ × Γ → ℂ) (Γ × Γ)),
    map_zero, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    LinearMap.pi_apply, Finset.sum_apply, ite_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p', Finset.sum_eq_single q']
  · cases h : PrincipalBundle.holonomyPairComp Γ p' q' <;> simp [Pi.single_apply, eq_comm]
  · intro q _ hq
    simp [Ne.symm hq]
  · simp
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [Pi.single_apply, Ne.symm hp]
  · simp

/-- `A = A_{S¹}` of the trivial line bundle is the space of functions on holonomy pairs. -/
def circleSectionsEquiv (Γ : Type) [Group Γ] :
    (trivialLineBundle (ConjGroupoid Γ)).Sections ≃ₗ[ℂ] (Γ × Γ → ℂ) :=
  LinearEquiv.funCongrLeft ℂ ℂ (conjGroupoidHomEquiv Γ).symm

theorem circleSectionsEquiv_symm_apply {Γ : Type} [Group Γ] (a : Γ × Γ → ℂ)
    (f : Σ X Y : ConjGroupoid Γ, X ⟶ Y) :
    @id ℂ ((circleSectionsEquiv Γ).symm a f) = a (conjGroupoidHomEquiv Γ f) := rfl

/-- Agreement (FQ (3.29)): the counit of `A = A_{S¹}` for the trivial line bundle, transported
along the holonomy pairs, is the untwisted counit `ε(a) = Σ_x a⟨x, e⟩`.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem counit_circleSectionsEquiv {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (a : Γ × Γ → ℂ) :
    (trivialLineBundle (ConjGroupoid Γ)).counit ((circleSectionsEquiv Γ).symm a) =
      DijkgraafWitten.untwistedCounit Γ a := by
  rw [counit_trivialLineBundle, DijkgraafWitten.untwistedCounit, LinearMap.sum_apply]
  exact Fintype.sum_equiv (ActionCategory.objEquiv (ConjAct Γ) Γ).symm _ _ fun _ => rfl

/-- The `(p, q)` coefficient of an element of `(ι → ℂ) ⊗ (κ → ℂ)`. -/
theorem piScalarRight_apply_apply {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (t : (ι → ℂ) ⊗[ℂ] (κ → ℂ)) (p : ι) (q : κ) :
    TensorProduct.piScalarRight ℂ ℂ (ι → ℂ) κ t q p =
      TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.proj p) (LinearMap.proj q) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add s t hs ht => rw [map_add, Pi.add_apply, Pi.add_apply, hs, ht, map_add, map_add]

/-- Agreement (FQ (3.29)): the coproduct of `A = A_{S¹}` for the trivial line bundle, transported
along the holonomy pairs, is the untwisted coproduct, so the composite `f ≫ g` of `ConjGroupoid Γ`
is `holonomyPairComp`.
Catalogue: qt-con-multiplication-m-on-the-coalgebra-a. -/
theorem comulTotal_circleSectionsEquiv {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (a : Γ × Γ → ℂ) :
    TensorProduct.map (circleSectionsEquiv Γ).toLinearMap (circleSectionsEquiv Γ).toLinearMap
      ((trivialLineBundle (ConjGroupoid Γ)).comulTotal ((circleSectionsEquiv Γ).symm a)) =
      DijkgraafWitten.untwistedComul Γ a := by
  apply (TensorProduct.piScalarRight ℂ ℂ (Γ × Γ → ℂ) (Γ × Γ)).injective
  rw [DijkgraafWitten.untwistedComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  funext q p
  rw [piScalarRight_apply_apply, ← LinearMap.comp_apply (TensorProduct.map _ _),
    ← TensorProduct.map_comp]
  simp only [LinearMap.pi_apply]
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  by_cases h : q₁ = p₂ * p₁ * p₂⁻¹
  · subst h
    have hp : PrincipalBundle.holonomyPairComp Γ (p₁, p₂) (p₂ * p₁ * p₂⁻¹, q₂) =
        some (p₁, q₂ * p₂) := if_pos rfl
    rw [hp]
    have := comulTotal_proj (trivialLineBundle (ConjGroupoid Γ))
      (X := ⟨(), p₁⟩) (Y := ⟨(), p₂ * p₁ * p₂⁻¹⟩) (Z := ⟨(), q₂ * (p₂ * p₁ * p₂⁻¹) * q₂⁻¹⟩)
      ⟨ConjAct.toConjAct p₂, rfl⟩ ⟨ConjAct.toConjAct q₂, rfl⟩ ((circleSectionsEquiv Γ).symm a)
    refine (congrArg (TensorProduct.lid ℂ ℂ) (this.trans (comul_trivialLineBundle _ _ _))).trans ?_
    exact (TensorProduct.lid ℂ ℂ).apply_symm_apply _
  · have hp : PrincipalBundle.holonomyPairComp Γ (p₁, p₂) (q₁, q₂) = none := if_neg h
    rw [hp]
    have := comulTotal_proj_of_ne (trivialLineBundle (ConjGroupoid Γ))
      (X := ⟨(), p₁⟩) (Y := ⟨(), p₂ * p₁ * p₂⁻¹⟩) (Y' := ⟨(), q₁⟩)
      (Z := ⟨(), q₂ * q₁ * q₂⁻¹⟩)
      ⟨ConjAct.toConjAct p₂, rfl⟩ ⟨ConjAct.toConjAct q₂, rfl⟩
      (fun h' => h (congrArg Sigma.snd h').symm) ((circleSectionsEquiv Γ).symm a)
    exact (congrArg (TensorProduct.lid ℂ ℂ) this).trans (map_zero _)

/-- Characterisation (unit law): `m(1 ⊗ b) = b`. Catches `1 = δ_⟨e,e⟩`.
Catalogue: qt-con-canonical-unit-element-of-a. -/
theorem untwistedMul_one_left {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (b : Γ × Γ → ℂ) : DijkgraafWitten.untwistedMul Γ (DijkgraafWitten.untwistedOne Γ ⊗ₜ b) = b := by
  ext ⟨z, h⟩
  simp [DijkgraafWitten.untwistedMul, DijkgraafWitten.untwistedOne, ite_mul]

/-- Characterisation (unit law): `m(a ⊗ 1) = a`. Catches `1 = δ_⟨e,e⟩`.
Catalogue: qt-con-canonical-unit-element-of-a. -/
theorem untwistedMul_one_right {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (a : Γ × Γ → ℂ) : DijkgraafWitten.untwistedMul Γ (a ⊗ₜ DijkgraafWitten.untwistedOne Γ) = a := by
  ext ⟨z, h⟩
  simp [DijkgraafWitten.untwistedMul, DijkgraafWitten.untwistedOne, mul_ite, inv_mul_eq_one]

/-- Characterisation (unit and counit): `ε(1) = 1` in the untwisted `A`. Catches a unit that is
not supported on `x = e` or is scaled.
Catalogue: qt-con-canonical-unit-element-of-a. -/
theorem untwistedCounit_untwistedOne {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    DijkgraafWitten.untwistedCounit Γ (DijkgraafWitten.untwistedOne Γ) = 1 := by
  simp [DijkgraafWitten.untwistedCounit, DijkgraafWitten.untwistedOne]

/-- Characterisation (unit and coproduct): `Δ1 = 1 ⊗ 1` in the untwisted `A`. Catches
`1 = δ_⟨e,e⟩`, for which `Δ1` has the summand `δ_⟨e,g⟩ ⊗ δ_⟨e,g⁻¹⟩`.
Catalogue: qt-con-canonical-unit-element-of-a. -/
theorem untwistedComul_untwistedOne {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    DijkgraafWitten.untwistedComul Γ (DijkgraafWitten.untwistedOne Γ) =
      DijkgraafWitten.untwistedOne Γ ⊗ₜ DijkgraafWitten.untwistedOne Γ := by
  apply (TensorProduct.piScalarRight ℂ ℂ (Γ × Γ → ℂ) (Γ × Γ)).injective
  rw [DijkgraafWitten.untwistedComul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  funext ⟨q₁, q₂⟩ ⟨p₁, p₂⟩
  simp only [LinearMap.pi_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, Pi.smul_apply, smul_eq_mul,
    PrincipalBundle.holonomyPairComp, DijkgraafWitten.untwistedOne]
  by_cases h : q₁ = p₂ * p₁ * p₂⁻¹
  · rw [if_pos h]
    subst h
    by_cases h1 : p₁ = 1 <;> simp [h1, DijkgraafWitten.untwistedOne]
  · rw [if_neg h]
    by_cases h1 : p₁ = 1
    · subst h1
      simp only [mul_one, mul_inv_cancel] at h
      simp [h]
    · simp [h1]

/-- Test (trivial group: `A*` is the ground field): the product is multiplication of scalars.
Catches a sign or normalisation of the product.
Catalogue: qt-def-dual-algebra-a-of-the-circle-coalgebra. -/
theorem dualMul_unit (ξ η : (trivialLineBundle (SingleObj Unit)).DualSections) :
    (trivialLineBundle (SingleObj Unit)).dualMul ξ η ⟨(), (), ()⟩ (1 : ℂ) =
      ξ ⟨(), (), ()⟩ (1 : ℂ) * η ⟨(), (), ()⟩ (1 : ℂ) := by
  rw [MultiplicativeLineBundle.dualMul, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_apply, Finset.sum_eq_single ⟨(), (), (), ((), ())⟩]
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.single_apply]
    erw [Pi.single_eq_same]
    rfl
  · rintro ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ _ h
    exact absurd rfl h
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The dual basis vector `δ*_f ∈ A*` of the trivial line bundle. -/
def dualDelta {N : Type} [Groupoid.{0} N] [DecidableEq N] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (f : Σ X Y : N, X ⟶ Y) :
    (trivialLineBundle N).DualSections :=
  Pi.single f (LinearMap.id : ℂ →ₗ[ℂ] ℂ)

/-- Characterisation (FQ (4.1), composable pair): `δ*_f δ*_g = δ*_{f ≫ g}` for the trivial line
bundle. Catches a sign or scale on the product and the factors in the other order.
Catalogue: qt-def-dual-algebra-a-of-the-circle-coalgebra. -/
theorem dualMul_delta {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] {X Y Z : N}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (trivialLineBundle N).dualMul (dualDelta ⟨X, Y, f⟩) (dualDelta ⟨Y, Z, g⟩) =
      dualDelta ⟨X, Z, f ≫ g⟩ := by
  have hs : ∀ i : Σ X Y : N, X ⟶ Y, dualDelta i i = (LinearMap.id : ℂ →ₗ[ℂ] ℂ) :=
    fun i => Pi.single_eq_same _ _
  have h0 : ∀ {i j : Σ X Y : N, X ⟶ Y}, i ≠ j → dualDelta j i = 0 :=
    fun h => Pi.single_eq_of_ne h _
  rw [MultiplicativeLineBundle.dualMul, LinearMap.sum_apply, LinearMap.sum_apply,
    Finset.sum_eq_single ⟨X, Y, Z, (f, g)⟩]
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.single_apply, hs]
    refine congrArg (Pi.single _) (LinearMap.ext_ring ?_)
    change TensorProduct.lid ℂ ℂ (TensorProduct.map LinearMap.id LinearMap.id
      ((TensorProduct.lid ℂ ℂ).symm 1)) = (1 : ℂ)
    simp
  · rintro ⟨X', Y', Z', f', g'⟩ _ hp
    by_cases h1 : (⟨X', Y', f'⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Y, f⟩
    · by_cases h2 : (⟨Y', Z', g'⟩ : Σ X Y : N, X ⟶ Y) = ⟨Y, Z, g⟩
      · exfalso
        apply hp
        cases h1
        cases h2
        rfl
      · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
          h0 h2, map_zero]
    · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply,
        h0 h1, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Characterisation (FQ (4.1), extension by zero): `δ*_f δ*_g = 0` when `f : X ⟶ Y`,
`g : Y' ⟶ Z` and `Y ≠ Y'`. Catches a product that does not vanish on non-composable pairs.
Catalogue: qt-def-dual-algebra-a-of-the-circle-coalgebra. -/
theorem dualMul_delta_of_ne {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] {X Y Y' Z : N} (f : X ⟶ Y)
    (g : Y' ⟶ Z) (hY : Y ≠ Y') :
    (trivialLineBundle N).dualMul (dualDelta ⟨X, Y, f⟩) (dualDelta ⟨Y', Z, g⟩) = 0 := by
  have h0 : ∀ {i j : Σ X Y : N, X ⟶ Y}, i ≠ j → dualDelta j i = 0 :=
    fun h => Pi.single_eq_of_ne h _
  rw [MultiplicativeLineBundle.dualMul, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_eq_zero ?_
  rintro ⟨X₁, Y₁, Z₁, f₁, g₁⟩ _
  by_cases h1 : (⟨X₁, Y₁, f₁⟩ : Σ X Y : N, X ⟶ Y) = ⟨X, Y, f⟩
  · have h2 : (⟨Y₁, Z₁, g₁⟩ : Σ X Y : N, X ⟶ Y) ≠ ⟨Y', Z, g⟩ := by
      intro h2
      exact hY ((congrArg (fun s : Σ X Y : N, X ⟶ Y => s.2.1) h1).symm.trans
        (congrArg Sigma.fst h2))
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply, h0 h2,
      map_zero]
  · simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply, h0 h1,
      map_zero, LinearMap.zero_apply]

/-- Test (trivial group: the unit of `A* = ℂ` is `1`). Catches a unit other than `⟪1_X, ·⟫`.
Catalogue: qt-def-dual-algebra-a-of-the-circle-coalgebra. -/
theorem dualOne_unit :
    (trivialLineBundle (SingleObj Unit)).dualOne ⟨(), (), ()⟩ (1 : ℂ) = 1 := by
  rw [MultiplicativeLineBundle.dualOne]
  simp only [Finset.sum_apply, Finset.univ_unique, Finset.sum_singleton]
  erw [Pi.single_eq_same]
  change inner ℂ (1 : ℂ) (1 : ℂ) = 1
  simp

/-- Test (FQ (4.1), any finite groupoid, trivial bundle): `1 = Σ_X δ*_{𝟙 X}`, one dual basis
vector on each identity and nothing on the other morphisms. Catches a unit scaled by 2, and
a unit on the wrong morphisms or weighted per object.
Catalogue: qt-def-dual-algebra-a-of-the-circle-coalgebra. -/
theorem dualOne_trivialLineBundle {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] :
    (trivialLineBundle N).dualOne = ∑ X : N, dualDelta ⟨X, X, 𝟙 X⟩ := by
  rw [MultiplicativeLineBundle.dualOne]
  refine Finset.sum_congr rfl fun X _ => congrArg (Pi.single _) (LinearMap.ext fun z => ?_)
  change inner ℂ (1 : ℂ) (@id ℂ z) = @id ℂ z
  simp [RCLike.inner_apply]

/-- Complex conjugation as an antiinvolution of the trivial coalgebra `ℂ`. -/
def conjAntiinvolution : Coalgebra.Antiinvolution ℂ where
  bar := (starLinearEquiv ℂ (A := ℂ)).toLinearMap
  bar_bar a := star_star a
  comul_bar a n x y h := by
    apply (TensorProduct.lid ℂ ℂ).injective
    have h' := congrArg (TensorProduct.lid ℂ ℂ) h
    simp only [CommSemiring.comul_apply, TensorProduct.lid_tmul, map_sum, smul_eq_mul,
      one_mul] at h' ⊢
    simp [h', star_mul]

/-- `ℂ` with complex conjugation as a unitary coalgebra. -/
def conjUnitaryStructure : Coalgebra.UnitaryStructure ℂ :=
  { conjAntiinvolution with
    inner_comul_left := fun a b c => by
      simp [conjAntiinvolution, RCLike.inner_apply]; ring
    inner_comul_right := fun a b c => by
      simp [conjAntiinvolution, RCLike.inner_apply] }

/-- `ℂ` with complex conjugation is a unitary coalgebra, (A.3) with the conjugate `c̄`.
Catches `c` in place of `c̄` in (A.3).
Catalogue: qt-def-unitary-coalgebra. -/
theorem exists_unitaryStructure_complex :
    ∃ U : Coalgebra.UnitaryStructure ℂ, ∀ z, U.bar z = star z :=
  ⟨conjUnitaryStructure, fun _ => rfl⟩

/-- Non-instance: `-conj` is conjugate-linear and involutive but does not reverse `Δ`
(`Δ(-1) = 1 ⊗ -1 ≠ (-1) ⊗ (-1)`). Catches dropping the coproduct condition.
Catalogue: qt-def-unitary-coalgebra. -/
theorem not_antiinvolution_neg_star :
    ¬ ∃ σ : Coalgebra.Antiinvolution ℂ, ∀ z, σ.bar z = -star z := by
  rintro ⟨σ, hσ⟩
  have h := σ.comul_bar 1 1 ![1] ![1] (by simp)
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hσ, CommSemiring.comul_apply] at h
  have h' := congrArg (TensorProduct.lid ℂ ℂ) h
  simp at h'
  norm_num at h'

/-- Non-instance: the zero map is conjugate-linear and reverses `Δ` (both sides vanish), but it
is not involutive. Catches dropping `(ā)‾ = a`.
Catalogue: qt-def-unitary-coalgebra. -/
theorem not_antiinvolution_zero :
    ¬ ∃ σ : Coalgebra.Antiinvolution ℂ, ∀ z, σ.bar z = 0 := by
  rintro ⟨σ, hσ⟩
  have h := σ.bar_bar 1
  rw [hσ] at h
  exact zero_ne_one h

/-- Characterisation: a unitary coalgebra is a unitary comodule over itself ((A.3) ⇒ (A.4)).
Catches `a` in place of `ā` in (A.4).
Catalogue: qt-def-unitary-comodule. -/
theorem rightComoduleSelf_isUnitary {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Coalgebra ℂ A] (U : Coalgebra.UnitaryStructure A) :
    (RightComodule.self ℂ A).IsUnitary U := fun x y a => U.inner_comul_left x y a

/-- Characterisation (FQ §A over the ground field): every right comodule over the unitary
coalgebra `(ℂ, conj)` is unitary, since the counit law forces `Δx = x ⊗ 1`. Catches `a` in place
of `ā` in (A.4), at `a = i`.
Catalogue: qt-def-unitary-comodule. -/
theorem isUnitary_conjUnitaryStructure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : RightComodule ℂ ℂ E) : P.IsUnitary conjUnitaryStructure := by
  have hε : (Coalgebra.counit (R := ℂ) (A := ℂ)) = LinearMap.id :=
    LinearMap.ext (CommSemiring.counit_apply ℂ)
  have hc : ∀ x, P.coact x = x ⊗ₜ[ℂ] (1 : ℂ) := fun x => by
    have h := LinearMap.congr_fun P.coact_counit x
    rw [hε, LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    conv_rhs => rw [← TensorProduct.rid_symm_apply, ← h]
    simp
  intro x y a
  rw [hc, hc, TensorProduct.inner_tmul, TensorProduct.inner_tmul]
  change _ * inner ℂ (1 : ℂ) a = _ * inner ℂ (star a) (1 : ℂ)
  simp [RCLike.inner_apply]

/-- Characterisation: a unitary coalgebra is a unitary left comodule over itself ((A.3) ⇒ the
mirror of (A.4)). Catches `a` in place of `ā` in the left unitarity condition.
Catalogue: qt-con-dual-left-comodule-structure. -/
theorem leftComoduleSelf_isUnitary {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    [Coalgebra ℂ A] (U : Coalgebra.UnitaryStructure A) :
    (LeftComodule.self ℂ A).IsUnitary U := fun x y a => U.inner_comul_right x a y

/-- Characterisation (FQ §A over the ground field, left version): every left comodule over the
unitary coalgebra `(ℂ, conj)` is unitary, since the counit law forces `Δx = 1 ⊗ x`. Catches `a` in
place of `ā` in the left unitarity condition, at `a = i`.
Catalogue: qt-con-dual-left-comodule-structure. -/
theorem leftIsUnitary_conjUnitaryStructure {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (P : LeftComodule ℂ ℂ E) : P.IsUnitary conjUnitaryStructure := by
  have hε : (Coalgebra.counit (R := ℂ) (A := ℂ)) = LinearMap.id :=
    LinearMap.ext (CommSemiring.counit_apply ℂ)
  have hc : ∀ x, P.coact x = (1 : ℂ) ⊗ₜ[ℂ] x := fun x => by
    have h := LinearMap.congr_fun P.counit_coact x
    rw [hε, LinearMap.rTensor_id, LinearMap.id_comp, LinearMap.comp_apply,
      LinearMap.id_apply] at h
    conv_rhs => rw [← TensorProduct.lid_symm_apply, ← h]
    simp
  intro x y a
  rw [hc, hc, TensorProduct.inner_tmul, TensorProduct.inner_tmul]
  change inner ℂ (1 : ℂ) a * _ = inner ℂ (star a) (1 : ℂ) * _
  simp [RCLike.inner_apply]

/-- Characterisation (FQ p. 38): `⟨e, Δ_{E*} e*⟩ = ⟨Δ_E e, e*⟩`. Catches a sign.
Catalogue: qt-con-dual-left-comodule-structure. -/
theorem dualCoact_pairing {R C M : Type} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (P : RightComodule R C M) (f : Module.Dual R M) (m : M) :
    TensorProduct.rid R C ((Module.Dual.eval R M m).lTensor C (P.dualCoact f)) =
      P.matrixElement f m := by
  set b := Module.Free.chooseBasis R M
  have hm : P.matrixElement f m = ∑ i, b.repr m i • P.matrixElement f (b i) := by
    conv_lhs => rw [← b.sum_repr m]
    simp only [RightComodule.matrixElement, map_sum, map_smul]
  rw [hm, RightComodule.dualCoact, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change TensorProduct.rid R C ((Module.Dual.eval R M m).lTensor C
    (P.matrixElement f (b i) ⊗ₜ b.coord i)) = _
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Module.Dual.eval_apply]
  rfl

/-- Characterisation (counit law of the left comodule `E*`): `(ε ⊗ 1)(Δ e*) = e*`.
Catalogue: qt-con-dual-left-comodule-structure. -/
theorem dualCoact_counit {R C M : Type} [CommRing R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    (P : RightComodule R C M) (f : Module.Dual R M) :
    TensorProduct.lid R _ ((Coalgebra.counit (R := R) (A := C)).rTensor _ (P.dualCoact f)) = f := by
  set b := Module.Free.chooseBasis R M
  have key : ∀ m, Coalgebra.counit (R := R) (P.matrixElement f m) = f m := by
    intro m
    have h := congrArg f (LinearMap.congr_fun P.coact_counit m)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [← h, RightComodule.matrixElement]
    generalize P.coact m = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x c => simp [mul_comm]
    | add s t hs ht => simp [hs, ht]
  rw [RightComodule.dualCoact, LinearMap.sum_apply, map_sum, map_sum]
  conv_rhs => rw [← b.sum_dual_apply_smul_coord f]
  refine Finset.sum_congr rfl fun i _ => ?_
  change TensorProduct.lid R _ ((Coalgebra.counit (R := R) (A := C)).rTensor _
    (P.matrixElement f (b i) ⊗ₜ b.coord i)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, key]

open Classical in
/-- Characterisation (FQ (5.21)): `δ_{e⁻¹(p, q)} ↦ δ_p ⊗ δ_q`, the first circle pair in the first
factor. Catches the factors swapped.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsStateEquiv_single {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [Fintype Γ] [DecidableEq Γ] {Y : Type} [TopologicalSpace Y]
    (φ : Fin 3 → C(AddCircle (1 : ℝ), Y))
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) ≃
      (Γ × Γ) × (Γ × Γ)) (p q : Γ × Γ) :
    DijkgraafWitten.pantsStateEquiv Γ φ e (Pi.single (e.symm (p, q)) 1) =
      Pi.single p 1 ⊗ₜ Pi.single q 1 := by
  simp only [DijkgraafWitten.pantsStateEquiv, LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq]
  funext i j
  by_cases hi : i = q <;> by_cases hj : j = p <;>
    simp [hi, hj, Prod.ext_iff, LinearEquiv.coe_curry,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]

open Classical in
/-- Characterisation: the inverse sends `δ_p ⊗ δ_q` to `δ_{e⁻¹(p, q)}`.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsStateEquiv_symm_tmul {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [Fintype Γ] [DecidableEq Γ] {Y : Type} [TopologicalSpace Y]
    (φ : Fin 3 → C(AddCircle (1 : ℝ), Y))
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) ≃
      (Γ × Γ) × (Γ × Γ)) (p q : Γ × Γ) :
    (DijkgraafWitten.pantsStateEquiv Γ φ e).symm (Pi.single p 1 ⊗ₜ Pi.single q 1) =
      Pi.single (e.symm (p, q)) 1 := by
  rw [LinearEquiv.symm_apply_eq, pantsStateEquiv_single]

/-- The trivial metrized line `ℂ`. -/
def trivialLine : MetrizedLine.{0} := ⟨ℂ, Module.finrank_self ℂ⟩

/-- Agreement (FQ p. 19 and (5.21)): the domain of `pantsStateEquiv`, functions on the classes of
`C'_Y`, is the library's `E(Y)` of the untwisted theory, `invariantL2Sections` of the trivial line
bundle over `C'_Y` (finitely many classes): a linear equivalence evaluating a section at any
representative of a class.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem exists_invariantL2Sections_equiv {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    {Y : Type} [TopologicalSpace Y] (φ : Fin 3 → C(AddCircle (1 : ℝ), Y))
    [Finite (Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)))]
    (hiso : ∀ {P Q : PrincipalBundle.BoundaryBasedBundle Γ φ} (f : P ⟶ Q), IsIso f) :
    ∃ E : ((Functor.const (PrincipalBundle.BoundaryBasedBundle Γ φ)).obj
        trivialLine).invariantL2Sections ≃ₗ[ℂ]
        (Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) → ℂ),
      ∀ s P, E s (Quotient.mk _ P) = @id ℂ (s.1 P) := by
  have hout : ∀ (s : ((Functor.const (PrincipalBundle.BoundaryBasedBundle Γ φ)).obj
      trivialLine).invariantL2Sections) (P : PrincipalBundle.BoundaryBasedBundle Γ φ),
      s.1 (Quotient.mk _ P).out = s.1 P := fun s P =>
    s.2.1 (Quotient.mk_out (s := isIsomorphicSetoid _) P).some.hom
  refine ⟨{ toFun := fun s c => @id ℂ (s.1 c.out)
            invFun := fun f => ⟨fun P => f (Quotient.mk _ P), And.intro (fun P P' g =>
              congrArg f (Quotient.sound (s := isIsomorphicSetoid _)
                (Nonempty.intro (@asIso _ _ _ _ g (hiso g))))) Summable.of_finite⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun s => Subtype.ext (funext fun P => hout s P)
            right_inv := fun f => funext fun c => congrArg f (Quotient.out_eq c) }, ?_⟩
  exact fun s P => hout s P

/-- Characterisation (FQ (5.21), the constant function): `1 ↦ 1 ⊗ 1`. Catches a scale on the
isomorphism.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsStateEquiv_one {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    [Fintype Γ] [DecidableEq Γ] {Y : Type} [TopologicalSpace Y]
    (φ : Fin 3 → C(AddCircle (1 : ℝ), Y))
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) ≃
      (Γ × Γ) × (Γ × Γ)) :
    DijkgraafWitten.pantsStateEquiv Γ φ e 1 = 1 ⊗ₜ 1 := by
  classical
  let _ : Fintype (Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ))) :=
    Fintype.ofEquiv _ e.symm
  have h1 : (1 : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) → ℂ) =
      ∑ p : Γ × Γ, ∑ q : Γ × Γ, Pi.single (e.symm (p, q)) 1 := by
    rw [← Fintype.sum_prod_type', ← Finset.univ_sum_single
      (1 : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ φ)) → ℂ)]
    exact Fintype.sum_equiv e _ _ fun c => by simp
  rw [h1, ← Finset.univ_sum_single (1 : Γ × Γ → ℂ), TensorProduct.sum_tmul]
  simp only [map_sum, TensorProduct.tmul_sum, pantsStateEquiv_single, Pi.one_apply]

/-- The trivial bundle `Y₃ × Γ → Y₃` over the pair of pants, `Γ` acting by right
translation. -/
abbrev trivialPantsBundle (Γ : Type) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ] :
    PrincipalBundle.{0} Γ standardPants :=
  letI : MulAction Γᵐᵒᵖ (standardPants × Γ) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Γᵐᵒᵖ (standardPants × Γ) := ⟨(continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).mul
      (MulOpposite.continuous_unop.comp continuous_fst))⟩
  { E := standardPants × Γ
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (standardPants × Γ)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_source, Set.preimage_univ]
        target_eq := by simp only [Homeomorph.toOpenPartialHomeomorph_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

/-- The trivial bundle over `Y₃` with the basepoint `(p₀, g)` over circle `0` and
`(p_k, 1)` over circles `1, 2`. -/
abbrev shiftedPantsBundle {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
    (g : Γ) : PrincipalBundle.BoundaryBasedBundle Γ DijkgraafWitten.pantsBoundary where
  bundle := trivialPantsBundle Γ
  point := ![(DijkgraafWitten.pantsBoundary 0 0, g), (DijkgraafWitten.pantsBoundary 1 0, 1),
    (DijkgraafWitten.pantsBoundary 2 0, 1)]
  proj_point i := by fin_cases i <;> rfl

/-- A path in `Y₃ × Γ` keeps its `Γ`-coordinate (`Γ` discrete). -/
theorem snd_path_one {Γ : Type} [TopologicalSpace Γ] [DiscreteTopology Γ]
    (γ : C(unitInterval, standardPants × Γ)) : (γ 1).2 = (γ 0).2 :=
  PreconnectedSpace.constant inferInstance (continuous_snd.comp γ.continuous)

/-- Test (FQ p. 33, `Y₃` with a basepoint on each boundary circle): the basepoints `φ_k 0` are
`1/4`, `-1/4` and `i`.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsBoundary_basepoints :
    ((DijkgraafWitten.pantsBoundary 0 0 : standardPants) : ℂ) = 1 / 4 ∧
      ((DijkgraafWitten.pantsBoundary 1 0 : standardPants) : ℂ) = -(1 / 4) ∧
      ((DijkgraafWitten.pantsBoundary 2 0 : standardPants) : ℂ) = Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [DijkgraafWitten.pantsBoundary, standardPantsBoundary, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ContinuousMap.coe_mk,
      AddCircle.toCircle_zero, Circle.coe_one, mul_one] <;> norm_num

/-- Test (FQ Figure 1): `pantsPath k` runs from the basepoint `p_k` of circle `k` to the
basepoint `p₂` of the positively oriented circle.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsPath_endpoints (k : Fin 2) :
    DijkgraafWitten.pantsPath k 0 = DijkgraafWitten.pantsBoundary k.castSucc 0 ∧
      DijkgraafWitten.pantsPath k 1 = DijkgraafWitten.pantsBoundary 2 0 := by
  fin_cases k <;> refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    simp only [DijkgraafWitten.pantsPath, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val, neg_mul,
      one_mul, neg_sub, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one,
      Complex.ofReal_zero, sub_zero, sub_self, zero_div, zero_add, zero_sub, zero_mul, add_zero,
      DijkgraafWitten.pantsBoundary, standardPantsBoundary, Fin.castSucc_zero, Fin.castSucc_one,
      AddCircle.toCircle_zero, Circle.coe_one, mul_one] <;>
    norm_num

/-- Characterisation (FQ Figure 1, p. 33): the trivial bundle over `Y₃` whose basepoint over
circle `0` is shifted by `g` has holonomies `⟨1, g⟩ × ⟨1, 1⟩` and no others.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem hasPantsHolonomy_shiftedPantsBundle_iff {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] (g : Γ) (p : (Γ × Γ) × (Γ × Γ)) :
    DijkgraafWitten.HasPantsHolonomy (shiftedPantsBundle g) p ↔ p = ((1, g), (1, 1)) := by
  obtain ⟨h00, h01⟩ := pantsPath_endpoints 0
  obtain ⟨h10, h11⟩ := pantsPath_endpoints 1
  have hz : (((0 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [Set.Icc.coe_zero]; exact QuotientAddGroup.mk_zero _
  have ho : (((1 : unitInterval) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [Set.Icc.coe_one]; exact AddCircle.coe_period (p := (1 : ℝ))
  have hoz := ho.trans hz.symm
  constructor
  · rintro ⟨⟨⟨γ₀, h0, -, h1⟩, ⟨γ₁, h0', -, h1'⟩⟩, ⟨δ₀, k0, -, k1⟩, ⟨δ₁, k0', -, k1'⟩⟩
    have e₀ := snd_path_one γ₀
    have e₁ := snd_path_one γ₁
    have f₀ := snd_path_one δ₀
    have f₁ := snd_path_one δ₁
    rw [h0, h1] at e₀
    rw [h0', h1'] at e₁
    rw [k0, k1] at f₀
    rw [k0', k1'] at f₁
    change g * p.1.1 = g at e₀
    change 1 * p.2.1 = 1 at e₁
    change 1 * p.1.2 = g at f₀
    change 1 * p.2.2 = 1 at f₁
    rw [mul_eq_left] at e₀
    rw [one_mul] at e₁ f₀ f₁
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
    simp only at e₀ e₁ f₀ f₁
    rw [e₀, e₁, f₀, f₁]
  · rintro rfl
    refine ⟨⟨⟨⟨fun t => ((DijkgraafWitten.pantsBoundary 0 ((t : ℝ) : AddCircle (1 : ℝ)), g) :
        standardPants × Γ), by fun_prop⟩, ?_, fun _ => rfl, ?_⟩,
      ⟨⟨fun t => ((DijkgraafWitten.pantsBoundary 1 ((t : ℝ) : AddCircle (1 : ℝ)), 1) :
        standardPants × Γ), by fun_prop⟩, ?_, fun _ => rfl, ?_⟩⟩,
      ⟨⟨fun t => ((DijkgraafWitten.pantsPath 0 t, g) : standardPants × Γ), by fun_prop⟩, ?_,
        fun _ => rfl, ?_⟩,
      ⟨⟨fun t => ((DijkgraafWitten.pantsPath 1 t, 1) : standardPants × Γ), by fun_prop⟩, ?_,
        fun _ => rfl, ?_⟩⟩
    · exact Prod.ext (congrArg (DijkgraafWitten.pantsBoundary 0) hz) rfl
    · exact Prod.ext (congrArg (DijkgraafWitten.pantsBoundary 0) hoz) (mul_one g).symm
    · exact Prod.ext (congrArg (DijkgraafWitten.pantsBoundary 1) hz) rfl
    · exact Prod.ext (congrArg (DijkgraafWitten.pantsBoundary 1) hoz) (mul_one 1).symm
    · exact Prod.ext h00 rfl
    · exact Prod.ext h01 (one_mul g).symm
    · exact Prod.ext h10 rfl
    · exact Prod.ext h11 (one_mul 1).symm

/-- Test (FQ Figure 1, `Γ = ℤ/2`): some based bundle over `Y₃` has holonomies
`⟨1, g⟩ × ⟨1, 1⟩` for `g ≠ 1` and no others; in particular not `⟨g, g⟩ × ⟨1, 1⟩`,
`⟨1, 1⟩ × ⟨1, 1⟩`, `⟨1, g⟩ × ⟨g, 1⟩` nor `⟨1, g⟩ × ⟨1, g⟩`. Catches a dropped holonomy or
transport clause.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem exists_hasPantsHolonomy_iff :
    ∃ T : PrincipalBundle.BoundaryBasedBundle (Multiplicative (ZMod 2))
        DijkgraafWitten.pantsBoundary, ∀ p,
      DijkgraafWitten.HasPantsHolonomy T p ↔
        p = ((1, Multiplicative.ofAdd (1 : ZMod 2)), (1, 1)) :=
  ⟨shiftedPantsBundle (Multiplicative.ofAdd (1 : ZMod 2)),
    hasPantsHolonomy_shiftedPantsBundle_iff (Multiplicative.ofAdd (1 : ZMod 2))⟩

/-- Probe (FQ (5.20), the readers' swapped identification, `Γ = ℤ/2`): a holonomy identification
followed by the swap of the two circle pairs is never one: the class of a bundle with holonomies
`⟨1, g⟩ × ⟨1, 1⟩`, `g ≠ 1`, goes to `((1, g), (1, 1))` under `f` but to `((1, 1), (1, g))` under
the swap.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem not_isPantsHolonomyMap_swap :
    ∀ f : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle
        (Multiplicative (ZMod 2)) DijkgraafWitten.pantsBoundary)) →
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ×
          (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      DijkgraafWitten.IsPantsHolonomyMap f →
        ¬ DijkgraafWitten.IsPantsHolonomyMap (Prod.swap ∘ f) := by
  intro f hf hs
  have hT := (hasPantsHolonomy_shiftedPantsBundle_iff (Multiplicative.ofAdd (1 : ZMod 2))
    ((1, Multiplicative.ofAdd (1 : ZMod 2)), (1, 1))).2 rfl
  have h2 := hs _ _ hT
  rw [Function.comp_apply, hf _ _ hT] at h2
  exact absurd h2 (by decide)

open Classical in
/-- Test (FQ (5.21) with (5.20)): the class of a bundle with holonomies `⟨x₁, g₁⟩ × ⟨x₂, g₂⟩`
goes to `δ_⟨x₁,g₁⟩ ⊗ δ_⟨x₂,g₂⟩`.
Catalogue: qt-con-vector-space-isomorphism-e-y3-a-a. -/
theorem pantsHolonomyStateEquiv_single {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] [Fintype Γ] [DecidableEq Γ]
    (e : Quotient (isIsomorphicSetoid (PrincipalBundle.BoundaryBasedBundle Γ
      DijkgraafWitten.pantsBoundary)) ≃ (Γ × Γ) × (Γ × Γ))
    (he : DijkgraafWitten.IsPantsHolonomyMap e)
    (T : PrincipalBundle.BoundaryBasedBundle Γ DijkgraafWitten.pantsBoundary)
    (p : (Γ × Γ) × (Γ × Γ)) (hT : DijkgraafWitten.HasPantsHolonomy T p) :
    DijkgraafWitten.pantsHolonomyStateEquiv Γ e he (Pi.single (Quotient.mk _ T) 1) =
      Pi.single p.1 1 ⊗ₜ Pi.single p.2 1 := by
  have h := pantsStateEquiv_single DijkgraafWitten.pantsBoundary e (e (Quotient.mk _ T)).1
    (e (Quotient.mk _ T)).2
  rw [Prod.mk.eta, Equiv.symm_apply_apply, he T p hT] at h
  exact h

/-- Test (FQ p. 25: `Γ` trivial, `A* = ℂ`, `Φ` is one point): exactly one class of simple
`ℂ`-modules. Catches labels without the quotient by isomorphism.
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem simpleIsoClass_complex :
    Nonempty (ModuleCat.SimpleIsoClass ℂ) ∧ Subsingleton (ModuleCat.SimpleIsoClass ℂ) := by
  refine ⟨⟨Quotient.mk _ ⟨ModuleCat.of ℂ ℂ, show IsSimpleModule ℂ ℂ from inferInstance⟩⟩,
    ⟨fun x y => Quotient.inductionOn₂ x y fun M N => Quotient.sound ?_⟩⟩
  have hM := isSimpleModule_iff_finrank_eq_one.1 M.property
  have hN := isSimpleModule_iff_finrank_eq_one.1 N.property
  have := Module.finite_of_finrank_eq_succ hM
  have := Module.finite_of_finrank_eq_succ hN
  exact ⟨ObjectProperty.isoMk _
    (LinearEquiv.ofFinrankEq (R := ℂ) M.obj N.obj (hM.trans hN.symm)).toModuleIso⟩

/-- Degenerate (zero ring): there are no simple modules, so `Φ` is empty.
Catalogue: qt-def-label-set-of-irreducible-corepresentations. -/
theorem isEmpty_simpleIsoClass_punit : IsEmpty (ModuleCat.SimpleIsoClass PUnit.{1}) := by
  refine ⟨fun x => Quotient.inductionOn x fun M => ?_⟩
  have := M.property.nontrivial
  have : Subsingleton M.obj := Module.subsingleton PUnit M.obj
  exact false_of_nontrivial_of_subsingleton M.obj

/-- The carrier `F(ℤ/2) = ℂ^{ℤ/2}` with its `L²` (counting measure) inner product. -/
abbrev FunZTwo : Type := EuclideanSpace ℂ (Fin 2)

/-- The delta function `δ_i` at `i ∈ ℤ/2`. -/
def delta (i : Fin 2) : FunZTwo := EuclideanSpace.single i 1

/-- Evaluation at `i`, as a linear functional (the `i`-th coordinate). -/
def ev (i : Fin 2) : FunZTwo →ₗ[ℂ] ℂ := (PiLp.basisFun 2 ℂ (Fin 2)).coord i

@[simp] theorem ev_apply (i : Fin 2) (a : FunZTwo) : ev i a = a i := by
  rw [ev, Module.Basis.coord_apply, PiLp.basisFun_repr]

theorem delta_apply (i j : Fin 2) : delta i j = if j = i then 1 else 0 := by simp [delta]

@[simp] theorem delta_same (i : Fin 2) : delta i i = 1 := by rw [delta_apply, if_pos rfl]

@[simp] theorem delta_zero_one : delta 0 1 = 0 := by rw [delta_apply, if_neg (by decide)]

@[simp] theorem delta_one_zero : delta 1 0 = 0 := by rw [delta_apply, if_neg (by decide)]

/-- Every `a ∈ F(ℤ/2)` is `a(0) δ₀ + a(1) δ₁`. -/
theorem eq_sum_delta (a : FunZTwo) : a = a 0 • delta 0 + a 1 • delta 1 := by
  ext i
  fin_cases i <;> simp [delta]

/-- Linear maps out of `F(ℤ/2)` agree if they agree on `δ₀`, `δ₁`. -/
theorem linearMap_ext {M : Type} [AddCommMonoid M] [Module ℂ M] {f g : FunZTwo →ₗ[ℂ] M}
    (h0 : f (delta 0) = g (delta 0)) (h1 : f (delta 1) = g (delta 1)) : f = g :=
  LinearMap.ext fun a => by
    rw [eq_sum_delta a, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

/-- The coproduct of `F(ℤ/2)`, dual to addition in `ℤ/2`: `Δa = Σ_{x+y=z} a(z) δ_x ⊗ δ_y`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, prose.
Catalogue: qt-def-unitary-coalgebra. -/
def comulZTwo : FunZTwo →ₗ[ℂ] FunZTwo ⊗[ℂ] FunZTwo :=
  (ev 0).smulRight (delta 0 ⊗ₜ delta 0 + delta 1 ⊗ₜ delta 1) +
    (ev 1).smulRight (delta 0 ⊗ₜ delta 1 + delta 1 ⊗ₜ delta 0)

theorem comulZTwo_apply (a : FunZTwo) :
    comulZTwo a = a 0 • (delta 0 ⊗ₜ delta 0 + delta 1 ⊗ₜ delta 1) +
      a 1 • (delta 0 ⊗ₜ delta 1 + delta 1 ⊗ₜ delta 0) := by
  simp only [comulZTwo, LinearMap.add_apply, LinearMap.smulRight_apply, ev_apply]

theorem comulZTwo_delta_zero :
    comulZTwo (delta 0) = delta 0 ⊗ₜ delta 0 + delta 1 ⊗ₜ delta 1 := by
  rw [comulZTwo_apply, delta_same, delta_zero_one, one_smul, zero_smul, add_zero]

theorem comulZTwo_delta_one :
    comulZTwo (delta 1) = delta 0 ⊗ₜ delta 1 + delta 1 ⊗ₜ delta 0 := by
  rw [comulZTwo_apply, delta_same, delta_one_zero, one_smul, zero_smul, zero_add]

/-- The basis `δ_j ⊗ δ_k` of `F(ℤ/2) ⊗ F(ℤ/2)`. -/
def tensorBasis : Module.Basis (Fin 2 × Fin 2) ℂ (FunZTwo ⊗[ℂ] FunZTwo) :=
  (PiLp.basisFun 2 ℂ (Fin 2)).tensorProduct (PiLp.basisFun 2 ℂ (Fin 2))

/-- The coefficient of `δ_j ⊗ δ_k`. -/
def coeff (j k : Fin 2) : FunZTwo ⊗[ℂ] FunZTwo →ₗ[ℂ] ℂ := tensorBasis.coord (j, k)

theorem coeff_tmul (j k : Fin 2) (u v : FunZTwo) : coeff j k (u ⊗ₜ v) = u j * v k := by
  simp only [coeff, tensorBasis, Module.Basis.coord_apply,
    Module.Basis.tensorProduct_repr_tmul_apply, PiLp.basisFun_repr, smul_eq_mul]
  exact mul_comm _ _

/-- Elements of `F(ℤ/2) ⊗ F(ℤ/2)` agree if all their coefficients do. -/
theorem tensor_ext {u v : FunZTwo ⊗[ℂ] FunZTwo} (h : ∀ j k, coeff j k u = coeff j k v) :
    u = v :=
  tensorBasis.repr.injective (Finsupp.ext fun ⟨j, k⟩ => h j k)

theorem coeff_comul_zero_zero (a : FunZTwo) : coeff 0 0 (comulZTwo a) = a 0 := by
  simp only [comulZTwo_apply, map_add, map_smul, coeff_tmul, delta_same, delta_zero_one,
    delta_one_zero, smul_eq_mul, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

theorem coeff_comul_zero_one (a : FunZTwo) : coeff 0 1 (comulZTwo a) = a 1 := by
  simp only [comulZTwo_apply, map_add, map_smul, coeff_tmul, delta_same, delta_zero_one,
    delta_one_zero, smul_eq_mul, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

theorem coeff_comul_one_zero (a : FunZTwo) : coeff 1 0 (comulZTwo a) = a 1 := by
  simp only [comulZTwo_apply, map_add, map_smul, coeff_tmul, delta_same, delta_zero_one,
    delta_one_zero, smul_eq_mul, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

theorem coeff_comul_one_one (a : FunZTwo) : coeff 1 1 (comulZTwo a) = a 0 := by
  simp only [comulZTwo_apply, map_add, map_smul, coeff_tmul, delta_same, delta_zero_one,
    delta_one_zero, smul_eq_mul, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add]

/-- Characterisation (FQ §A): the `(j, k)` coefficient of `Δa` is `a(j + k)`, i.e. `a(0)` on the
diagonal and `a(1)` off it. -/
theorem coeff_comul (a : FunZTwo) (j k : Fin 2) :
    coeff j k (comulZTwo a) = if j = k then a 0 else a 1 := by
  fin_cases j <;> fin_cases k <;>
    simp [coeff_comul_zero_zero, coeff_comul_zero_one, coeff_comul_one_zero, coeff_comul_one_one]

/-- `F(ℤ/2)` as a coalgebra: `Δ` dual to the group law, `ε(a) = a(0)` (FQ §A: `ε(f) = f(1)`).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, prose.
Catalogue: qt-def-unitary-coalgebra. -/
instance instCoalgebraFunZTwo : Coalgebra ℂ FunZTwo where
  comul := comulZTwo
  counit := ev 0
  coassoc := by
    refine linearMap_ext ?_ ?_ <;>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comulZTwo_delta_zero,
        comulZTwo_delta_one, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.assoc_tmul] <;>
      abel
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;>
      simp only [LinearMap.comp_apply, comulZTwo_delta_zero, comulZTwo_delta_one, map_add,
        LinearMap.rTensor_tmul, ev_apply, delta_same, delta_zero_one, delta_one_zero,
        TensorProduct.mk_apply, TensorProduct.zero_tmul, add_zero, zero_add]
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ <;>
      simp only [LinearMap.comp_apply, comulZTwo_delta_zero, comulZTwo_delta_one, map_add,
        LinearMap.lTensor_tmul, ev_apply, delta_same, delta_zero_one, delta_one_zero,
        LinearMap.flip_apply, TensorProduct.mk_apply, TensorProduct.tmul_zero, add_zero, zero_add]

theorem comul_eq : (comul (R := ℂ) (A := FunZTwo)) = comulZTwo := rfl

theorem counit_eq : (counit (R := ℂ) (A := FunZTwo)) = ev 0 := rfl

/-- `F(ℤ/2)` has dimension `2`, the order of the group (rank 2, not the ground field). -/
theorem finrank_funZTwo : Module.finrank ℂ FunZTwo = 2 := finrank_euclideanSpace_fin

/-- `δ₁` is not grouplike, so `F(ℤ/2)` is the function coalgebra of the GROUP `ℤ/2`
(dual to its multiplication), not that of a two-point set. -/
theorem comulZTwo_delta_one_ne : comulZTwo (delta 1) ≠ delta 1 ⊗ₜ[ℂ] delta 1 := fun h => by
  have h' := congrArg (coeff 0 1) h
  rw [coeff_comul, coeff_tmul, delta_one_zero, zero_mul, if_neg (by decide), delta_same] at h'
  exact one_ne_zero h'

/-- The antiinvolution `ā(x) = conj a(-x)` of `F(ℤ/2)` (FQ p. 21:
`ā([T]) = \overline{a([T]⁻¹)}`); on `ℤ/2`, `-x = x`, so it is conjugation of the values.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, p. 21, prose (proof of
Theorem 3.21).
Catalogue: qt-def-unitary-coalgebra. -/
def barZTwo : FunZTwo →ₗ⋆[ℂ] FunZTwo where
  toFun a := WithLp.toLp 2 fun i => star (a i)
  map_add' a b := by
    ext i
    simp [star_add]
  map_smul' c a := by
    ext i
    simp [star_mul']

@[simp] theorem barZTwo_apply (a : FunZTwo) (i : Fin 2) : barZTwo a i = star (a i) := rfl

/-- `Σ conj(y_i(j)) conj(x_i(k)) = conj (Σ x_i(k) y_i(j))`. -/
theorem star_sum_mul {n : ℕ} (x y : Fin n → FunZTwo) (j k : Fin 2) :
    ∑ i, star (y i j) * star (x i k) = star (∑ i, x i k * y i j) := by
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [star_mul', mul_comm]

/-- `F(ℤ/2)` with `ā(x) = conj a(-x)` is a coalgebra with antiinvolution: `Δā = Σ ȳᵢ ⊗ x̄ᵢ`.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, formula (A.3).
Catalogue: qt-def-unitary-coalgebra. -/
def antiinvolutionZTwo : Coalgebra.Antiinvolution FunZTwo where
  bar := barZTwo
  bar_bar a := by
    ext i
    simp
  comul_bar a n x y h := by
    rw [comul_eq] at h ⊢
    refine tensor_ext fun j k => ?_
    have hc := congrArg (coeff k j) h
    rw [coeff_comul, map_sum] at hc
    simp only [coeff_tmul] at hc
    rw [coeff_comul, map_sum]
    simp only [coeff_tmul, barZTwo_apply, star_sum_mul, ← hc]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · simp [hjk, hjk.symm]

@[simp] theorem inner_delta_left (i : Fin 2) (v : FunZTwo) : inner ℂ (delta i) v = v i := by
  rw [delta, EuclideanSpace.inner_single_left, map_one, one_mul]

@[simp] theorem inner_delta_right (v : FunZTwo) (i : Fin 2) :
    inner ℂ v (delta i) = starRingEnd ℂ (v i) := by
  rw [delta, EuclideanSpace.inner_single_right, one_mul]

/-- `F(ℤ/2)` with its counting `L²` inner product and `ā(x) = conj a(-x)` is a unitary coalgebra:
by (A.3), `(Δa, b ⊗ c)` equals both `(a ⊗ c̄, Δb)` and `(b̄ ⊗ a, Δc)`, which follows by
reindexing the sums (FQ, p. 21).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, formula (A.3).
Catalogue: qt-def-unitary-coalgebra. -/
def unitaryStructureZTwo : Coalgebra.UnitaryStructure FunZTwo :=
  { antiinvolutionZTwo with
    inner_comul_left := fun a b c => by
      simp only [comul_eq, comulZTwo_apply, antiinvolutionZTwo, smul_add, TensorProduct.smul_tmul',
        inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_smul_left,
        inner_smul_right, inner_delta_left, inner_delta_right, barZTwo_apply, Complex.star_def,
        starRingEnd_self_apply]
      ring
    inner_comul_right := fun a b c => by
      simp only [comul_eq, comulZTwo_apply, antiinvolutionZTwo, smul_add, TensorProduct.smul_tmul',
        inner_add_left, inner_add_right, TensorProduct.inner_tmul, inner_smul_left,
        inner_smul_right, inner_delta_left, inner_delta_right, barZTwo_apply, Complex.star_def,
        starRingEnd_self_apply]
      ring }

/-- Characterisation: the antiinvolution of the unitary coalgebra `F(ℤ/2)` is `ā(x) = conj a(x)`
(`-x = x` in `ℤ/2`); in particular `bar (i • δ₀) = -i • δ₀`, so it is not the identity. -/
theorem unitaryStructureZTwo_bar_apply (a : FunZTwo) (i : Fin 2) :
    unitaryStructureZTwo.bar a i = star (a i) := rfl

theorem unitaryStructureZTwo_bar_ne_id :
    unitaryStructureZTwo.bar (Complex.I • delta 0) ≠ Complex.I • delta 0 := fun h => by
  have h' := congrArg (fun v : FunZTwo => v 0) h
  simp only [unitaryStructureZTwo_bar_apply, PiLp.smul_apply, delta_same, smul_eq_mul, mul_one,
    Complex.star_def, Complex.conj_I] at h'
  exact absurd (congrArg Complex.im h') (by norm_num)

/-- Example (not cocommutative): on the `2 × 2` matrices with `Δ e_{ij} = Σ_k s_k e_{ik} ⊗ e_{kj}`,
`s = (1, 2)`, the map `e_{ij} ↦ (s_j / s_i) e_{ji}` is an antiinvolution, `Δā = Σ ȳᵢ ⊗ x̄ᵢ` with
the two factors exchanged. Catches `Σ x̄ᵢ ⊗ ȳᵢ`, which no cocommutative example tells apart.
Catalogue: qt-def-unitary-coalgebra. -/
theorem exists_antiinvolution_weightedMatrix :
    ∃ σ : Coalgebra.Antiinvolution WeightedMatrix,
      ∀ a, σ.bar a = WeightedMatrix.twist WeightedMatrix.weight a :=
  ⟨⟨WeightedMatrix.twist WeightedMatrix.weight,
    WeightedMatrix.twist_twist WeightedMatrix.weight_ne_zero WeightedMatrix.star_weight,
    WeightedMatrix.comul_twist WeightedMatrix.weight_ne_zero⟩, fun _ => rfl⟩

/-- Non-instance: on the weighted matrix coalgebra with the Euclidean inner product of the
entries, `ē_{ij} = (s_j / s_i) e_{ji}` satisfies `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)` for all `a`, `b`, `c`
but not `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)`: at `a = e₀₀`, `b = e₀₁`, `c = e₁₀` the sides are `2` and
`1 / 2`. So the first equality of (A.3) does not follow from the second.
Catalogue: qt-def-unitary-coalgebra. -/
theorem not_unitaryStructure_weightedMatrix_weight :
    ¬ ∃ U : Coalgebra.UnitaryStructure WeightedMatrix,
      ∀ a, U.bar a = WeightedMatrix.twist WeightedMatrix.weight a := by
  rintro ⟨U, hU⟩
  have h := U.inner_comul_left (WeightedMatrix.unit 0 0) (WeightedMatrix.unit 0 1)
    (WeightedMatrix.unit 1 0)
  rw [hU, WeightedMatrix.inner_comul_unit, WeightedMatrix.inner_tmul_twist_comul_unit] at h
  norm_num at h

/-- Non-instance: on the same coalgebra, `ē_{ij} = (s_i / s_j) e_{ji}` satisfies
`(Δa, b ⊗ c) = (a ⊗ c̄, Δb)` for all `a`, `b`, `c` but not `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)`: at
`a = e₀₀`, `b = e₀₁`, `c = e₁₀` the sides are `2` and `1 / 2`. So the second equality of (A.3)
does not follow from the first.
Catalogue: qt-def-unitary-coalgebra. -/
theorem not_unitaryStructure_weightedMatrix_inv_weight :
    ¬ ∃ U : Coalgebra.UnitaryStructure WeightedMatrix,
      ∀ a, U.bar a = WeightedMatrix.twist WeightedMatrix.weight⁻¹ a := by
  rintro ⟨U, hU⟩
  have h := U.inner_comul_right (WeightedMatrix.unit 0 0) (WeightedMatrix.unit 0 1)
    (WeightedMatrix.unit 1 0)
  rw [hU, WeightedMatrix.inner_comul_unit, WeightedMatrix.inner_twist_tmul_comul_unit] at h
  norm_num at h

/-- The group `ℤ/2` (written multiplicatively), the gauge group of the smallest genuine theory. -/
abbrev ZTwo : Type := Multiplicative (ZMod 2)

/-- `ℤ/2 // ℤ/2` has two distinct objects (the two holonomies), so not every two of its
arrows compose. -/
theorem conjGroupoid_zTwo_two_objects :
    ActionCategory.objEquiv (ConjAct ZTwo) ZTwo (1 : ZTwo) ≠
      ActionCategory.objEquiv (ConjAct ZTwo) ZTwo (Multiplicative.ofAdd 1) := fun h =>
  absurd ((ActionCategory.objEquiv (ConjAct ZTwo) ZTwo).injective h) (by decide)

/-!
### The coalgebra laws for every multiplicative line bundle, and a twisted bundle

The tests above read `comulTotal`, `counit` and `conj` on the trivial bundle.  Here the laws of
a coalgebra with antiinvolution and the two compatibilities with the `L²` inner product are
stated for every multiplicative line bundle over a finite groupoid, and the three maps are
computed for the bundle of a circle-valued cocycle, in particular for the Pauli lines over
`ℤ/2 × ℤ/2`, where the twist changes signs.
-/

/-- Characterisation (coalgebra law, every bundle): the coproduct is coassociative,
`(Δ ⊗ 1)Δ = (1 ⊗ Δ)Δ` up to the associator of the tensor product. The proof uses the
associativity of the gluing isomorphisms of the lines.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_coassoc {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) :
    (TensorProduct.assoc ℂ K.Sections K.Sections K.Sections).toLinearMap ∘ₗ
        K.comulTotal.rTensor K.Sections ∘ₗ K.comulTotal =
      K.comulTotal.lTensor K.Sections ∘ₗ K.comulTotal :=
  LinearMap.ext K.comulTotal_coassoc

/-- Characterisation (left counit law, every bundle): `(ε ⊗ 1)(Δa) = 1 ⊗ a`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_rTensor_comulTotal {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) :
    K.counit.rTensor K.Sections ∘ₗ K.comulTotal = TensorProduct.mk ℂ ℂ K.Sections 1 :=
  LinearMap.ext K.rTensor_counit_comulTotal

/-- Characterisation (right counit law, every bundle): `(1 ⊗ ε)(Δa) = a ⊗ 1`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_lTensor_comulTotal {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) :
    K.counit.lTensor K.Sections ∘ₗ K.comulTotal = (TensorProduct.mk ℂ K.Sections ℂ).flip 1 :=
  LinearMap.ext K.lTensor_counit_comulTotal

/-- Characterisation (the source's claim, every bundle): with `Δ` and `ε` the sections are a
coalgebra in the sense of Mathlib.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem exists_coalgebra_comulTotal_counit {N : Type} [Groupoid.{0} N] [Fintype N]
    [DecidableEq N] [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) :
    ∃ C : Coalgebra ℂ K.Sections, C.comul = K.comulTotal ∧ C.counit = K.counit :=
  ⟨{ comul := K.comulTotal
     counit := K.counit
     coassoc := comulTotal_coassoc K
     rTensor_counit_comp_comul := counit_rTensor_comulTotal K
     lTensor_counit_comp_comul := counit_lTensor_comulTotal K }, rfl, rfl⟩

/-- Characterisation (involution, every bundle): `ā̄ = a`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_conj {N : Type} [Groupoid.{0} N] (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N)
    (a : K.Sections) : K.conj (K.conj a) = a :=
  K.conj_conj a

/-- Characterisation (the defining identification, every bundle): the value `ā(f)` is the vector
of `L_f` with `⟪ā(f), v⟫ = ⟪1_X, v · a(f⁻¹)⟫`, the product read in the line over the identity
of the source of `f`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_conj {N : Type} [Groupoid.{0} N] (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N)
    (a : K.Sections) {X Y : N} (f : X ⟶ Y) (v : K.line f) :
    inner ℂ (K.conj a ⟨X, Y, f⟩) v =
      inner ℂ (K.unit X) (K.mul (Groupoid.comp_inv f) (v ⊗ₜ a ⟨Y, X, Groupoid.inv f⟩)) :=
  K.inner_lineConj f _ v

/-- Characterisation (no choice of side, every bundle): the same value is given by the product
in the other order, read in the line over the identity of the target of `f`:
`⟪ā(f), v⟫ = ⟪1_Y, a(f⁻¹) · v⟫`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_conj' {N : Type} [Groupoid.{0} N] (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N)
    (a : K.Sections) {X Y : N} (f : X ⟶ Y) (v : K.line f) :
    inner ℂ (K.conj a ⟨X, Y, f⟩) v =
      inner ℂ (K.unit Y) (K.mul (Groupoid.inv_comp f) (a ⟨Y, X, Groupoid.inv f⟩ ⊗ₜ v)) :=
  (K.isConj_lineConj f _).inner_eq' _ v

/-- Characterisation (norms, every bundle): conjugation preserves the norm of each value.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem norm_conj {N : Type} [Groupoid.{0} N] (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N)
    (a : K.Sections) {X Y : N} (f : X ⟶ Y) :
    ‖K.conj a ⟨X, Y, f⟩‖ = ‖a ⟨Y, X, Groupoid.inv f⟩‖ :=
  (K.isConj_lineConj f _).norm_eq

/-- Characterisation (antiinvolution of the coalgebra, every bundle): the coproduct of `ā` is the
coproduct of `a` with its two factors exchanged and conjugated, `Δā = (¯ ⊗ ¯)(τ Δa)`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_conj {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) (a : K.Sections) :
    K.comulTotal (K.conj a) =
      TensorProduct.map K.conj K.conj
        (TensorProduct.comm ℂ K.Sections K.Sections (K.comulTotal a)) :=
  K.comulTotal_conj a

/-- Characterisation (counit and antiinvolution, every bundle): `ε(ā)` is the complex conjugate
of `ε(a)`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_conj {N : Type} [Groupoid.{0} N] [Fintype N]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) (a : K.Sections) :
    K.counit (K.conj a) = starRingEnd ℂ (K.counit a) :=
  K.counit_conj a

/-- Characterisation (first compatibility with the `L²` inner product, every bundle):
`(Δa, b ⊗ c) = (a ⊗ c̄, Δb)`, the sections being read in `L2Sections`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_comulTotal_left {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) (a b c : K.Sections) :
    inner ℂ (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
        (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal a))
        ((WithLp.linearEquiv 2 ℂ K.Sections).symm b ⊗ₜ[ℂ]
          (WithLp.linearEquiv 2 ℂ K.Sections).symm c) =
      inner ℂ ((WithLp.linearEquiv 2 ℂ K.Sections).symm a ⊗ₜ[ℂ]
          (WithLp.linearEquiv 2 ℂ K.Sections).symm (K.conj c))
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal b)) :=
  K.inner_comulTotal_left a b c

/-- Characterisation (second compatibility with the `L²` inner product, every bundle):
`(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem inner_comulTotal_right {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)]
    (K : Groupoid.MultiplicativeLineBundle.{0, 0, 0} N) (a b c : K.Sections) :
    inner ℂ (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
        (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal a))
        ((WithLp.linearEquiv 2 ℂ K.Sections).symm b ⊗ₜ[ℂ]
          (WithLp.linearEquiv 2 ℂ K.Sections).symm c) =
      inner ℂ ((WithLp.linearEquiv 2 ℂ K.Sections).symm (K.conj b) ⊗ₜ[ℂ]
          (WithLp.linearEquiv 2 ℂ K.Sections).symm a)
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal c)) :=
  K.inner_comulTotal_right a b c

open Groupoid.MultiplicativeLineBundle in
/-- Test (twisted bundle): for the bundle of a circle-valued cocycle `c`, whose lines are `ℂ`
glued by `a ⊗ b ↦ c(f, g) a b`, the component of `Δa` at a composable pair is
`c(f, g)⁻¹ a(f ≫ g)`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_ofCocycle {N : Type} [Groupoid.{0} N] [Fintype N] [DecidableEq N]
    [∀ X Y : N, Fintype (X ⟶ Y)] [∀ X Y : N, DecidableEq (X ⟶ Y)] (c : CircleCocycle N)
    {X Y Z : N} (f : X ⟶ Y) (g : Y ⟶ Z) (a : (ofCocycle c).Sections) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.proj (⟨X, Y, f⟩ : Σ X Y : N, X ⟶ Y))
      (LinearMap.proj (⟨Y, Z, g⟩ : Σ X Y : N, X ⟶ Y)) ((ofCocycle c).comulTotal a)) =
      (c.1 f g : ℂ)⁻¹ * @id ℂ (a ⟨X, Z, f ≫ g⟩) := by
  have h := (ofCocycle c).map_proj_comulTotal (rfl : f ≫ g = f ≫ g) a
  refine (congrArg (TensorProduct.lid ℂ ℂ) h).trans ?_
  change TensorProduct.lid ℂ ℂ ((scaledMul (c.1 f g) (Circle.coe_ne_zero _)).symm
    (@id ℂ (a ⟨X, Z, f ≫ g⟩))) = _
  rw [scaledMul, LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.smulOfNeZero_symm_apply]
  rfl

open Groupoid.MultiplicativeLineBundle in
/-- Test (twisted bundle): for the bundle of a cocycle `c` the counit is the plain sum of the
values at the identities, the cocycle being normalised.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem counit_ofCocycle {N : Type} [Groupoid.{0} N] [Fintype N] (c : CircleCocycle N)
    (a : (ofCocycle c).Sections) :
    (ofCocycle c).counit a = ∑ X : N, @id ℂ (a ⟨X, X, 𝟙 X⟩) := by
  rw [(ofCocycle c).counit_apply]
  refine Finset.sum_congr rfl fun X _ => ?_
  change inner ℂ (1 : ℂ) (@id ℂ (a ⟨X, X, 𝟙 X⟩)) = @id ℂ (a ⟨X, X, 𝟙 X⟩)
  rw [RCLike.inner_apply, map_one, mul_one]

open Groupoid.MultiplicativeLineBundle in
/-- Test (twisted bundle): for the bundle of a cocycle `c` the antiinvolution is
`ā(f) = conj (c(f, f⁻¹) a(f⁻¹))`; the twist enters through the gluing of `L_f ⊗ L_{f⁻¹}`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_ofCocycle {N : Type} [Groupoid.{0} N] (c : CircleCocycle N)
    (a : (ofCocycle c).Sections) {X Y : N} (f : X ⟶ Y) :
    @id ℂ ((ofCocycle c).conj a ⟨X, Y, f⟩) =
      star ((c.1 f (Groupoid.inv f) : ℂ) * @id ℂ (a ⟨Y, X, Groupoid.inv f⟩)) := by
  have h := (ofCocycle c).inner_lineConj f (a ⟨Y, X, Groupoid.inv f⟩) (1 : ℂ)
  change inner ℂ (@id ℂ ((ofCocycle c).conj a ⟨X, Y, f⟩)) (1 : ℂ) = inner ℂ (1 : ℂ)
    ((c.1 f (Groupoid.inv f) : ℂ) * ((1 : ℂ) * @id ℂ (a ⟨Y, X, Groupoid.inv f⟩))) at h
  rw [RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, one_mul, one_mul] at h
  rw [← h, Complex.star_def, Complex.conj_conj]

/-- The object `x` of the groupoid of `ℤ/2 × ℤ/2` acting on itself by conjugation. -/
def pauliObj (x : Multiplicative (ZMod 2 × ZMod 2)) :
    ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)) := ⟨(), x⟩

/-- The morphism `⟨x, g⟩ : x ⟶ g x g⁻¹ = x` of the groupoid of `ℤ/2 × ℤ/2` acting on
itself by conjugation. -/
def pauliLoop (x g : Multiplicative (ZMod 2 × ZMod 2)) :
    @Quiver.Hom (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver (pauliObj x) (pauliObj x) :=
  ⟨ConjAct.toConjAct g, by
    change ConjAct.toConjAct g • x = x
    rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, mul_comm, inv_mul_cancel_left]⟩

/-- The morphism `⟨x, g⟩` as an index of the sections of a bundle over the groupoid. -/
abbrev pauliIdx (x g : Multiplicative (ZMod 2 × ZMod 2)) :
    Σ X Y : ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)), @Quiver.Hom _
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver X Y :=
  ⟨pauliObj x, pauliObj x, pauliLoop x g⟩

/-- These morphisms compose by the product of the group. -/
theorem pauliLoop_comp (x g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) :
    @CategoryStruct.comp (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toCategoryStruct _ _ _
      (pauliLoop x g₁) (pauliLoop x g₂) = pauliLoop x (g₂ * g₁) :=
  Subtype.ext (ActionCategory.comp_val _ _)

/-- Every such morphism is its own inverse. -/
theorem inv_pauliLoop (x g : Multiplicative (ZMod 2 × ZMod 2)) :
    Groupoid.inv (pauliLoop x g) = pauliLoop x g := by
  have hg : g * g = 1 := by revert g; decide
  have h1 : @CategoryStruct.comp (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toCategoryStruct _ _ _
      (pauliLoop x g) (pauliLoop x g) = 𝟙 (pauliObj x) := by
    rw [pauliLoop_comp, hg]
    exact Subtype.ext (ActionCategory.id_val (pauliObj x)).symm
  rw [Groupoid.inv_eq_inv]
  exact IsIso.inv_eq_of_hom_inv_id h1

open Groupoid.MultiplicativeLineBundle in
/-- Example (the Pauli lines over `ℤ/2 × ℤ/2`, a twisted bundle): the component of `Δa` at the
pair `⟨x, g₁⟩`, `⟨x, g₂⟩` is `(-1) ^ (g₁₂ g₂₁) a⟨x, g₂ g₁⟩`.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_pauli (a : (ofCocycle pauliCocycle).Sections)
    (x g₁ g₂ : Multiplicative (ZMod 2 × ZMod 2)) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.proj (pauliIdx x g₁))
      (LinearMap.proj (pauliIdx x g₂)) ((ofCocycle pauliCocycle).comulTotal a)) =
      ((pauliSign g₁ g₂ : ℤ) : ℂ) * @id ℂ (a (pauliIdx x (g₂ * g₁))) := by
  have key : ∀ k : @Quiver.Hom (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver (pauliObj x) (pauliObj x),
      k = pauliLoop x (g₂ * g₁) →
      @id ℂ (a ⟨_, _, k⟩) = @id ℂ (a (pauliIdx x (g₂ * g₁))) := by
    rintro k rfl
    rfl
  have h := comulTotal_ofCocycle pauliCocycle (pauliLoop x g₁) (pauliLoop x g₂) a
  rw [key _ (pauliLoop_comp x g₁ g₂)] at h
  have hs : ((pauliCocycle.1 (pauliLoop x g₁) (pauliLoop x g₂) : Circle) : ℂ)⁻¹ =
      ((pauliSign g₁ g₂ : ℤ) : ℂ) := by
    change ((signCircle (pauliSign g₁ g₂) : Circle) : ℂ)⁻¹ = _
    rcases Int.units_eq_one_or (pauliSign g₁ g₂) with h | h <;> rw [h] <;> simp [signCircle]
  rw [hs] at h
  exact h

open Groupoid.MultiplicativeLineBundle in
/-- Example (the Pauli lines, the twist is seen): the component of `Δa` at `⟨x, (0, 1)⟩`,
`⟨x, (1, 0)⟩` is minus the value of `a` at `⟨x, (1, 1)⟩`, and at the same pair in the other order
it is plus that value; for the trivial bundle both signs are plus.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem comulTotal_pauli_neg (a : (ofCocycle pauliCocycle).Sections)
    (x : Multiplicative (ZMod 2 × ZMod 2)) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (LinearMap.proj (pauliIdx x (Multiplicative.ofAdd (0, 1))))
        (LinearMap.proj (pauliIdx x (Multiplicative.ofAdd (1, 0))))
        ((ofCocycle pauliCocycle).comulTotal a)) =
      -@id ℂ (a (pauliIdx x (Multiplicative.ofAdd (1, 1)))) ∧
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (LinearMap.proj (pauliIdx x (Multiplicative.ofAdd (1, 0))))
        (LinearMap.proj (pauliIdx x (Multiplicative.ofAdd (0, 1))))
        ((ofCocycle pauliCocycle).comulTotal a)) =
      @id ℂ (a (pauliIdx x (Multiplicative.ofAdd (1, 1)))) := by
  constructor
  · rw [comulTotal_pauli,
      show pauliSign (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) = -1 by decide]
    simp
    rfl
  · rw [comulTotal_pauli,
      show pauliSign (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = 1 by decide]
    simp
    rfl

open Groupoid.MultiplicativeLineBundle in
/-- Example (the Pauli lines, a twisted antiinvolution): `ā⟨x, g⟩ = (-1) ^ (g₁ g₂) conj a⟨x, g⟩`,
so at `g = (1, 1)` the antiinvolution is minus the complex conjugation of the value, where the
trivial bundle gives plus.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_pauli (a : (ofCocycle pauliCocycle).Sections)
    (x g : Multiplicative (ZMod 2 × ZMod 2)) :
    @id ℂ ((ofCocycle pauliCocycle).conj a (pauliIdx x g)) =
      ((pauliSign g g : ℤ) : ℂ) * star (@id ℂ (a (pauliIdx x g))) := by
  have key : ∀ k : @Quiver.Hom (ConjGroupoid (Multiplicative (ZMod 2 × ZMod 2)))
      (@Groupoid.toCategory _ ActionCategory.instGroupoid).toQuiver (pauliObj x) (pauliObj x),
      k = pauliLoop x g → @id ℂ ((ofCocycle pauliCocycle).conj a (pauliIdx x g)) =
        star (((pauliCocycle.1 (pauliLoop x g) k : Circle) : ℂ) * @id ℂ (a ⟨_, _, k⟩)) →
      @id ℂ ((ofCocycle pauliCocycle).conj a (pauliIdx x g)) =
        ((pauliSign g g : ℤ) : ℂ) * star (@id ℂ (a (pauliIdx x g))) := by
    rintro k rfl h
    rw [h, star_mul', Complex.star_def]
    congr 1
    change (starRingEnd ℂ) ((signCircle (pauliSign g g) : Circle) : ℂ) = _
    rcases Int.units_eq_one_or (pauliSign g g) with h | h <;> rw [h] <;> simp [signCircle]
  exact key _ (inv_pauliLoop x g) (conj_ofCocycle pauliCocycle a (pauliLoop x g))

open Groupoid.MultiplicativeLineBundle in
/-- Example (the Pauli lines, the sign is seen): at `⟨x, (1, 1)⟩` the antiinvolution is minus the
complex conjugate of the value.
Catalogue: qt-con-explicit-coproduct-counit-and-antiinvolution-on-the-circle-c. -/
theorem conj_pauli_neg (a : (ofCocycle pauliCocycle).Sections)
    (x : Multiplicative (ZMod 2 × ZMod 2)) :
    @id ℂ ((ofCocycle pauliCocycle).conj a (pauliIdx x (Multiplicative.ofAdd (1, 1)))) =
      -star (@id ℂ (a (pauliIdx x (Multiplicative.ofAdd (1, 1))))) := by
  rw [conj_pauli,
    show pauliSign (Multiplicative.ofAdd (1, 1)) (Multiplicative.ofAdd (1, 1)) = -1 by decide]
  simp

end CoalgebraSanity

/-!
# Tests for the label set

`ModuleCat.SimpleIsoClass`: two simple modules have the same label exactly when they are
isomorphic; over a commutative ring the labels are the maximal ideals; the algebra `ℂ^X` of
functions on a finite set `X`, a product of copies of `ℂ`, has one label for each point of `X`;
and the algebra of `n × n` matrices, a single matrix factor, has exactly one label. The labels
of a finite product of rings are those of its factors, so that a product of full matrix
algebras has one label for each factor, the label of its column vectors; the same holds for
every ring isomorphic to such a product, and for every finite-dimensional semisimple complex
algebra, the group algebra of a finite group among them.
-/

namespace ModuleCat.SimpleIsoClassSanity

open CategoryTheory

universe u

section Labels

variable {B : Type u} [Ring B]

/-- Two simple modules have the same label exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (hM : IsSimpleModule B M) (hN : IsSimpleModule B N) :
    (Quotient.mk _ ⟨ModuleCat.of B M, hM⟩ : ModuleCat.SimpleIsoClass B) =
      Quotient.mk _ ⟨ModuleCat.of B N, hN⟩ ↔ Nonempty (M ≃ₗ[B] N) := by
  constructor
  · intro h
    obtain ⟨i⟩ := Quotient.exact h
    exact ⟨((ObjectProperty.ι _).mapIso i).toLinearEquiv⟩
  · rintro ⟨e⟩
    exact Quotient.sound ⟨ObjectProperty.isoMk _ e.toModuleIso⟩

/-- Every label is the label of a simple module. -/
theorem exists_mk_eq (x : ModuleCat.SimpleIsoClass B) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module B M) (hM : IsSimpleModule B M),
      (Quotient.mk _ ⟨ModuleCat.of B M, hM⟩ : ModuleCat.SimpleIsoClass B) = x :=
  Quotient.inductionOn x fun M => ⟨M.obj, inferInstance, inferInstance, M.property, rfl⟩

end Labels

section Commutative

/-- Over a commutative ring the labels are the maximal ideals: the label of a simple module goes
to its annihilator. -/
theorem exists_equiv_maximalSpectrum (R : Type u) [CommRing R] :
    ∃ e : ModuleCat.SimpleIsoClass R ≃ MaximalSpectrum R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M] (hM : IsSimpleModule R M),
        (e (Quotient.mk _ ⟨ModuleCat.of R M, hM⟩)).asIdeal = Module.annihilator R M := by
  refine ⟨⟨Quotient.lift (fun M => ⟨Module.annihilator R M.obj,
      @IsSimpleModule.annihilator_isMaximal _ _ _ _ _ M.property⟩) ?_,
    fun m => Quotient.mk _ ⟨ModuleCat.of R (R ⧸ m.asIdeal),
      isSimpleModule_iff_isCoatom.2 m.isMaximal.out⟩, ?_, ?_⟩, fun M _ _ hM => rfl⟩
  · rintro M N ⟨i⟩
    exact MaximalSpectrum.ext (((ObjectProperty.ι _).mapIso i).toLinearEquiv.annihilator_eq)
  · intro x
    induction x using Quotient.inductionOn with
    | _ M =>
      obtain ⟨I, -, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 M.property
      have hI : Module.annihilator R M.obj = I := by rw [e.annihilator_eq, I.annihilator_quotient]
      refine Quotient.sound ⟨ObjectProperty.isoMk _ (LinearEquiv.toModuleIso ?_)⟩
      exact (Submodule.quotEquivOfEq _ _ hI).trans e.symm
  · intro m
    exact MaximalSpectrum.ext Ideal.annihilator_quotient

/-- The maximal ideals of a finite power `ℂ^X` are the kernels of the evaluations. -/
theorem exists_equiv_maximalSpectrum_pi (X : Type) [Finite X] :
    Nonempty (X ≃ MaximalSpectrum (X → ℂ)) := by
  classical
  have := Fintype.ofFinite X
  have hmax : ∀ x : X, (RingHom.ker (Pi.evalRingHom (fun _ : X => ℂ) x)).IsMaximal := fun x =>
    RingHom.ker_isMaximal_of_surjective _ (Function.surjective_eval x)
  refine ⟨Equiv.ofBijective (fun x => ⟨_, hmax x⟩) ⟨fun x y hxy => ?_, fun m => ?_⟩⟩
  · by_contra hne
    have h1 : (Pi.single y 1 : X → ℂ) ∈ RingHom.ker (Pi.evalRingHom (fun _ : X => ℂ) x) := by
      rw [RingHom.mem_ker, Pi.evalRingHom_apply, Pi.single_eq_of_ne hne]
    have hker : RingHom.ker (Pi.evalRingHom (fun _ : X => ℂ) x) =
        RingHom.ker (Pi.evalRingHom (fun _ : X => ℂ) y) := congrArg MaximalSpectrum.asIdeal hxy
    rw [hker, RingHom.mem_ker, Pi.evalRingHom_apply, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  · obtain ⟨x, hx⟩ : ∃ x : X, (Pi.single x 1 : X → ℂ) ∉ m.asIdeal := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      refine m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [← Finset.univ_sum_single (1 : X → ℂ)]
      exact Ideal.sum_mem _ fun x _ => hall x
    refine ⟨x, MaximalSpectrum.ext ((hmax x).eq_of_le m.isMaximal.ne_top fun f hf => ?_)⟩
    rw [RingHom.mem_ker, Pi.evalRingHom_apply] at hf
    have h0 : f * Pi.single x 1 = 0 := by
      ext y
      rcases eq_or_ne y x with rfl | hy
      · rw [Pi.mul_apply, hf, zero_mul, Pi.zero_apply]
      · rw [Pi.mul_apply, Pi.single_eq_of_ne hy, mul_zero, Pi.zero_apply]
    exact (m.isMaximal.isPrime.mem_or_mem (h0 ▸ m.asIdeal.zero_mem)).resolve_right hx

/-- The commutative case of the decomposition into matrix factors: the algebra `ℂ^X` of functions
on a finite set, a product of copies of `ℂ` indexed by `X`, has as many labels as `X` has
points. -/
theorem card_pi_complex (X : Type) [Finite X] :
    Nat.card (ModuleCat.SimpleIsoClass (X → ℂ)) = Nat.card X := by
  obtain ⟨e, -⟩ := exists_equiv_maximalSpectrum (X → ℂ)
  obtain ⟨e'⟩ := exists_equiv_maximalSpectrum_pi X
  exact Nat.card_congr (e.trans e'.symm)

end Commutative

section Matrix

/-- A simple Artinian ring has exactly one label. -/
theorem nonempty_and_subsingleton_of_isSimpleRing (R : Type u) [Ring R] [IsSimpleRing R]
    [IsArtinianRing R] :
    Nonempty (ModuleCat.SimpleIsoClass R) ∧ Subsingleton (ModuleCat.SimpleIsoClass R) := by
  constructor
  · obtain ⟨I, hI⟩ := Ideal.exists_maximal R
    exact ⟨Quotient.mk _ ⟨ModuleCat.of R (R ⧸ I), isSimpleModule_iff_isCoatom.2 hI.out⟩⟩
  · refine ⟨fun x y => ?_⟩
    induction x using Quotient.inductionOn with
    | _ M =>
      induction y using Quotient.inductionOn with
      | _ N =>
        have hM : IsSimpleModule R M.obj := M.property
        have hN : IsSimpleModule R N.obj := N.property
        let eM := LinearEquiv.ofInjective (LinearMap.inl R M.obj N.obj) LinearMap.inl_injective
        let eN := LinearEquiv.ofInjective (LinearMap.inr R M.obj N.obj) LinearMap.inr_injective
        have : IsSimpleModule R (LinearMap.range (LinearMap.inl R M.obj N.obj)) :=
          IsSimpleModule.congr eM.symm
        have : IsSimpleModule R (LinearMap.range (LinearMap.inr R M.obj N.obj)) :=
          IsSimpleModule.congr eN.symm
        obtain ⟨e⟩ := IsSimpleRing.isIsotypic R (M.obj × N.obj)
          (LinearMap.range (LinearMap.inr R M.obj N.obj))
          (LinearMap.range (LinearMap.inl R M.obj N.obj))
        exact Quotient.sound ⟨ObjectProperty.isoMk _ ((eM.trans e).trans eN.symm).toModuleIso⟩

/-- A single matrix factor: the algebra of `n × n` complex matrices, `n ≥ 1`, has exactly one
label. -/
theorem matrix_complex (n : ℕ) [NeZero n] :
    Nonempty (ModuleCat.SimpleIsoClass (Matrix (Fin n) (Fin n) ℂ)) ∧
      Subsingleton (ModuleCat.SimpleIsoClass (Matrix (Fin n) (Fin n) ℂ)) := by
  have : IsArtinianRing (Matrix (Fin n) (Fin n) ℂ) := IsArtinianRing.of_finite ℂ _
  exact nonempty_and_subsingleton_of_isSimpleRing _

end Matrix

section Products

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The labels of a finite product of rings are the disjoint union of the labels of its factors:
a simple module over the factor `B i` has the label `(i, ·)` when the product acts on it through
its `i`-th projection. -/
theorem exists_equiv_sigma (B : ι → Type u) [∀ i, Ring (B i)] :
    ∃ e : (Σ i, ModuleCat.SimpleIsoClass (B i)) ≃ ModuleCat.SimpleIsoClass (∀ i, B i),
      ∀ (i : ι) (N : Type u) [AddCommGroup N] [Module (B i) N] (hN : IsSimpleModule (B i) N),
        ∃ hN' : IsSimpleModule (∀ i, B i)
            ((ModuleCat.restrictScalars (Pi.evalRingHom B i)).obj (ModuleCat.of (B i) N)),
          e ⟨i, Quotient.mk _ ⟨ModuleCat.of (B i) N, hN⟩⟩ = Quotient.mk _ ⟨_, hN'⟩ := by
  obtain ⟨e, he⟩ := ModuleCat.exists_equiv_sigma_simple B
  exact ⟨e, fun i N _ _ hN => he i ⟨ModuleCat.of (B i) N, hN⟩⟩

/-- The representation on which a matrix factor acts: the column vectors `ℂ^n` are a simple
module over the algebra of `n × n` matrices. -/
theorem isSimpleModule_matrix_column (n : ℕ) [NeZero n] :
    IsSimpleModule (Matrix (Fin n) (Fin n) ℂ) (Fin n → ℂ) := by
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨inferInstance, fun v hv w => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hv (funext hall)
  refine ⟨Matrix.of fun i k => if k = j then w i / v j else 0, funext fun i => ?_⟩
  simp [Matrix.mulVec, dotProduct, hj]

/-- Every label of a product `∏ M_{n_i}(ℂ)` of full matrix algebras is the label of the column
vectors `ℂ^{n_i}` of exactly one factor, on which the product acts through that factor. -/
theorem existsUnique_pi_matrix (n : ι → ℕ) [∀ i, NeZero (n i)]
    (x : ModuleCat.SimpleIsoClass (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) :
    ∃! i, ∃ h : IsSimpleModule (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)
        ((ModuleCat.restrictScalars
          (Pi.evalRingHom (fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ) i)).obj
          (ModuleCat.of (Matrix (Fin (n i)) (Fin (n i)) ℂ) (Fin (n i) → ℂ))),
      x = Quotient.mk _ ⟨_, h⟩ := by
  obtain ⟨e, he⟩ := exists_equiv_sigma fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ
  have hcol : ∀ i, ∃ h, e ⟨i, Quotient.mk _ ⟨ModuleCat.of (Matrix (Fin (n i)) (Fin (n i)) ℂ)
      (Fin (n i) → ℂ), isSimpleModule_matrix_column (n i)⟩⟩ = Quotient.mk _ ⟨_, h⟩ :=
    fun i => he i (Fin (n i) → ℂ) (isSimpleModule_matrix_column (n i))
  obtain ⟨⟨i, y⟩, rfl⟩ := e.surjective x
  have hy := (matrix_complex (n i)).2.elim y (Quotient.mk _
    ⟨ModuleCat.of (Matrix (Fin (n i)) (Fin (n i)) ℂ) (Fin (n i) → ℂ),
      isSimpleModule_matrix_column (n i)⟩)
  subst hy
  obtain ⟨h, hh⟩ := hcol i
  refine ⟨i, ⟨h, hh⟩, fun j ⟨h', hj⟩ => ?_⟩
  obtain ⟨h'', hh''⟩ := hcol j
  exact (congrArg Sigma.fst (e.injective (hj.trans hh''.symm))).symm

/-- The labels of a product `∏ M_{n_i}(ℂ)` of full matrix algebras are its factors. -/
theorem nonempty_equiv_pi_matrix (n : ι → ℕ) [∀ i, NeZero (n i)] :
    Nonempty (ModuleCat.SimpleIsoClass (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) ≃ ι) := by
  obtain ⟨e, -⟩ := exists_equiv_sigma fun i => Matrix (Fin (n i)) (Fin (n i)) ℂ
  have huniq : ∀ i, Nonempty (Unique
      (ModuleCat.SimpleIsoClass (Matrix (Fin (n i)) (Fin (n i)) ℂ))) := fun i => by
    have := (matrix_complex (n i)).2
    exact (matrix_complex (n i)).1.map fun x => ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
  have := fun i => (huniq i).some
  exact ⟨e.symm.trans (Equiv.sigmaUnique ι _)⟩

/-- Counting the matrix factors: a product `∏ M_{n_i}(ℂ)` of full matrix algebras has exactly
one label for each factor. -/
theorem card_pi_matrix (n : ι → ℕ) [∀ i, NeZero (n i)] :
    Nat.card (ModuleCat.SimpleIsoClass (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)) =
      Nat.card ι :=
  Nat.card_congr (nonempty_equiv_pi_matrix n).some

/-- The product `ℂ × M₂(ℂ) × M₃(ℂ)`, with factors of sizes `1`, `2` and `3`, has three
labels. -/
theorem card_pi_matrix_one_two_three :
    Nat.card (ModuleCat.SimpleIsoClass
      (∀ i : Fin 3, Matrix (Fin (i.val + 1)) (Fin (i.val + 1)) ℂ)) = 3 := by
  rw [card_pi_matrix fun i : Fin 3 => i.val + 1, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The label set is the index set of any decomposition into matrix factors: a ring isomorphic
to a product `∏ M_{n_i}(ℂ)` over `i ∈ ι` has the set `ι` of labels. -/
theorem nonempty_equiv_of_ringEquiv_pi_matrix {B : Type} [Ring B] (n : ι → ℕ)
    [∀ i, NeZero (n i)] (e : B ≃+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) :
    Nonempty (ModuleCat.SimpleIsoClass B ≃ ι) := by
  obtain ⟨f, -⟩ := ModuleCat.exists_equiv_simple_of_ringEquiv e
  exact ⟨f.symm.trans (nonempty_equiv_pi_matrix n).some⟩

/-- A finite-dimensional semisimple complex algebra is a product of full matrix algebras, and
its labels are the factors of the product, however it is decomposed. -/
theorem exists_algEquiv_pi_matrix_and_equiv (B : Type) [Ring B] [Algebra ℂ B]
    [IsSemisimpleRing B] [FiniteDimensional ℂ B] :
    ∃ (k : ℕ) (d : Fin k → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (B ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ∧
      Nonempty (ModuleCat.SimpleIsoClass B ≃ Fin k) := by
  obtain ⟨k, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ B
  exact ⟨k, d, hd, ⟨e⟩, nonempty_equiv_of_ringEquiv_pi_matrix d e.toRingEquiv⟩

/-- The group algebra of a finite group, the dual algebra of the coalgebra of functions on the
group, has finitely many labels, and at least one. -/
theorem finite_and_nonempty_monoidAlgebra (G : Type) [Group G] [Finite G] :
    Finite (ModuleCat.SimpleIsoClass (MonoidAlgebra ℂ G)) ∧
      Nonempty (ModuleCat.SimpleIsoClass (MonoidAlgebra ℂ G)) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  obtain ⟨k, d, hd, -, ⟨f⟩⟩ := exists_algEquiv_pi_matrix_and_equiv (MonoidAlgebra ℂ G)
  refine ⟨Finite.of_equiv _ f.symm, ?_⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (MonoidAlgebra ℂ G)
  exact ⟨Quotient.mk _ ⟨ModuleCat.of _ (MonoidAlgebra ℂ G ⧸ I),
    isSimpleModule_iff_isCoatom.2 hI.out⟩⟩

end Products

end ModuleCat.SimpleIsoClassSanity
