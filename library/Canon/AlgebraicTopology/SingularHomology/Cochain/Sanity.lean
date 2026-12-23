import Canon.AlgebraicTopology.SingularHomology.Cochain

open CategoryTheory Limits
open Simplicial
open scoped TensorProduct

universe u

namespace TopCat
namespace NormalizedSingularSanity

/-- The topological space with exactly one point. -/
abbrev point : TopCat.{0} :=
  TopCat.of PUnit.{1}

/-- In each degree the one-point space has at most one singular simplex. -/
theorem point_simplex_eq {n : ℕ} (x y : (toSSet.obj point) _⦋n⦌) : x = y := by
  refine (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t => ?_)
  exact Subsingleton.elim _ _

/-- The tautological singular `d`-simplex of the topological `d`-simplex, given by its identity
map. -/
noncomputable def idSimplex (d : ℕ) :
    (toSSet.obj (SimplexCategory.toTop.{0}.obj ⦋d⦌)) _⦋d⦌ :=
  ULift.up (𝟙 _)

variable (R : Type u) [CommRing R]
variable (X : TopCat.{u})

/-- The augmentation, seen as a `0`-cochain: it sends every vertex to `1`. -/
noncomputable def unitCochain : (normalizedSingularChains R X).X ((0 : ℕ) : ℤ) →ₗ[R]
    ModuleCat.of R R :=
  (Cofan.IsColimit.desc ((toSSet.obj X).isColimitCofanNormalizedChainComplex
      (ModuleCat.of R R) 0) (fun _ => 𝟙 (ModuleCat.of R R))).hom ∘ₗ
    (((toSSet.obj X).normalizedChainComplex
      (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
        (i := 0) rfl).hom.hom

/-- Elementwise form of `inv ≫ hom = 𝟙` for the isomorphism comparing the `k`-chains with the
degree-`k` term of the complex extended to `ℤ`. -/
theorem extendXIso_hom_inv_apply (k : ℕ)
    (w : ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).X k) :
    (((toSSet.obj X).normalizedChainComplex
        (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
          (i := k) rfl).hom.hom
      ((((toSSet.obj X).normalizedChainComplex
        (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
          (i := k) rfl).inv.hom w) = w := by
  have hcancel := (((toSSet.obj X).normalizedChainComplex
    (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
      (i := k) rfl).inv_hom_id
  exact congrArg (fun ψ => ψ.hom w) hcancel

/-- Let a map on normalized `n`-chains be given by its values `v` on nondegenerate simplices.
Evaluated at the chain of such a simplex `s`, it returns the value of `v` at `s`. -/
theorem desc_normalizedSimplexChain {n : ℕ}
    {A : ModuleCat.{u} R} (v : (toSSet.obj X).nonDegenerate n → (ModuleCat.of R R ⟶ A))
    (s : (toSSet.obj X) _⦋n⦌) (hs : s ∈ (toSSet.obj X).nonDegenerate n) :
    (Cofan.IsColimit.desc ((toSSet.obj X).isColimitCofanNormalizedChainComplex
        (ModuleCat.of R R) n) v).hom
      ((((toSSet.obj X).normalizedChainComplex
        (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
          (i := n) rfl).hom.hom (normalizedSimplexChain R X s)) = (v ⟨s, hs⟩).hom 1 := by
  have hval := Cofan.IsColimit.fac
    ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n) v ⟨s, hs⟩
  rw [normalizedSimplexChain, extendXIso_hom_inv_apply R X]
  exact congrArg (fun ψ => ψ.hom (1 : R)) hval

/-- Test: the singular simplex `id : Δᵈ → Δᵈ` does not factor through a smaller simplex, so it is
nondegenerate.
Catalogue: ht-def-nondegenerate-simplex. -/
theorem idSimplex_mem_nonDegenerate (d : ℕ) :
    idSimplex d ∈ (toSSet.obj (SimplexCategory.toTop.{0}.obj ⦋d⦌)).nonDegenerate d := by
  rintro ⟨m, hm, s, τ, hτ⟩
  -- A factorization makes `r` a retraction of the map induced by `s`.
  let r : SimplexCategory.toTop.{0}.obj ⦋m⦌ ⟶ SimplexCategory.toTop.{0}.obj ⦋d⦌ := τ.down
  have hsr : SimplexCategory.toTop.{0}.map s ≫ r = 𝟙 _ := congrArg ULift.down hτ
  have hvertex : ∀ k : Fin (d + 1),
      r (ULift.up (stdSimplex.vertex (S := ℝ) (s.toOrderHom k))) =
        ULift.up (stdSimplex.vertex (S := ℝ) k) := by
    intro k
    have hk := congrArg (fun φ : SimplexCategory.toTop.{0}.obj ⦋d⦌ ⟶
      SimplexCategory.toTop.{0}.obj ⦋d⦌ => φ (ULift.up (stdSimplex.vertex (S := ℝ) k))) hsr
    rw [← stdSimplex.map_vertex (S := ℝ) s.toOrderHom k]
    exact hk
  -- But `s` identifies two vertices, as `m < d`.
  obtain ⟨i, j, hij, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt s.toOrderHom <| by
    simp only [Fintype.card_fin]
    omega
  have hv := (hvertex i).symm.trans
    ((congrArg (fun a => r (ULift.up (stdSimplex.vertex (S := ℝ) a))) hs).trans (hvertex j))
  exact hij (stdSimplex.vertex_injective (S := ℝ) (congrArg ULift.down hv))

/-- Degenerate case: for a singular `0`-simplex `v`, the `1`-simplex `s₀ v` fails to be
nondegenerate.
Catalogue: ht-def-nondegenerate-simplex. -/
theorem σ_zero_notMem_nonDegenerate (v : (toSSet.obj X) _⦋0⦌) :
    (toSSet.obj X).σ 0 v ∉ (toSSet.obj X).nonDegenerate 1 := by
  refine (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 ?_
  exact SSet.σ_mem_degenerate (X := toSSet.obj X) 0 v

/-- Test in positive degrees: a point has no nonzero normalized singular chains there, whereas
the unnormalized chains would be a copy of `ℤ`.
Catalogue: ht-def-singular-chain-complex-2. -/
theorem isZero_normalizedSingularChainComplex_point_succ (k : ℕ) :
    IsZero ((normalizedSingularChains ℤ point).X ((k + 1 : ℕ) : ℤ)) := by
  -- Every simplex of positive dimension equals a degeneracy.
  have hdeg : ∀ z : (toSSet.obj point) _⦋k + 1⦌,
      z ∉ (toSSet.obj point).nonDegenerate (k + 1) := by
    intro z
    have hz := SSet.σ_mem_degenerate (X := toSSet.obj point) 0 ((toSSet.obj point).δ 0 z)
    rw [point_simplex_eq ((toSSet.obj point).σ 0 ((toSSet.obj point).δ 0 z)) z] at hz
    exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 hz
  refine IsZero.of_iso ?_
    (((toSSet.obj point).normalizedChainComplex (ModuleCat.of ℤ ℤ)).extendXIso
      ComplexShape.embeddingDownNatToInt (i := k + 1) rfl)
  rw [IsZero.iff_id_eq_zero]
  refine SSet.normalizedChainComplex_hom_ext _ fun z hz => ?_
  exact absurd hz (hdeg z)

/-- Test in degree zero: the module of singular `0`-chains of a point is isomorphic to `ℤ`.
Catalogue: ht-def-singular-chain-complex-2. -/
theorem normalizedSingularChainComplex_point_zero : Nonempty
    ((normalizedSingularChains ℤ point).X 0 ≅ ModuleCat.of ℤ ℤ) := by
  let pt : (toSSet.obj point) _⦋0⦌ :=
    (toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)
  have hpt : pt ∈ (toSSet.obj point).nonDegenerate 0 := by
    rw [SSet.nondegenerate_zero]
    trivial
  have hunique : Unique ((toSSet.obj point).nonDegenerate 0) :=
    { default := ⟨pt, hpt⟩
      uniq := fun _ => Subtype.ext (point_simplex_eq _ _) }
  exact ⟨((toSSet.obj point).normalizedChainComplex
      (ModuleCat.of ℤ ℤ)).extendXIso ComplexShape.embeddingDownNatToInt (i := 0) rfl ≪≫
    coproductUniqueIso fun _ : (toSSet.obj point).nonDegenerate 0 => ModuleCat.of ℤ ℤ⟩

/-- For a singular `1`-simplex `e` one has `d[e] = [d₀e] - [d₁e]`: the final vertex minus the
initial one.
Catalogue: ht-def-singular-chain-complex-2. -/
theorem normalizedSingularChainComplex_d_one_zero (e : (toSSet.obj X) _⦋1⦌) :
    ((normalizedSingularChains R X).d 1 0).hom (normalizedSimplexChain R X e) =
      normalizedSimplexChain R X ((toSSet.obj X).δ 0 e) -
        normalizedSimplexChain R X ((toSSet.obj X).δ 1 e) := by
  -- It is enough to compare the corresponding morphisms out of `R` and evaluate them at `1`.
  suffices hmor : (toSSet.obj X).ιNormalizedChainComplex (R := ModuleCat.of R R) e ≫
      (((toSSet.obj X).normalizedChainComplex
        (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
          (i' := 1) (i := 1) rfl).inv ≫
        (((toSSet.obj X).normalizedChainComplex
          (ModuleCat.of R R)).extend ComplexShape.embeddingDownNatToInt).d 1 0 =
      (toSSet.obj X).ιNormalizedChainComplex ((toSSet.obj X).δ 0 e) ≫
        (((toSSet.obj X).normalizedChainComplex
          (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
            (i' := 0) (i := 0) rfl).inv -
      (toSSet.obj X).ιNormalizedChainComplex ((toSSet.obj X).δ 1 e) ≫
        (((toSSet.obj X).normalizedChainComplex
          (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt
            (i' := 0) (i := 0) rfl).inv from
    congrArg (fun ψ => ψ.hom (1 : R)) hmor
  rw [HomologicalComplex.extend_d_eq _ _ (i' := 1) (j' := 0) (i := 1) (j := 0) rfl rfl]
  rw [Iso.inv_hom_id_assoc, SSet.ιNormalizedChainComplex_d_assoc]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Preadditive.sub_comp, ← sub_eq_add_neg]

/-- A point has no nonzero normalized singular `1`-cochains; without normalization there would be
a copy of `M`.
Catalogue: ht-def-singular-cochain-complex-2. -/
theorem isZero_normalizedSingularCochainComplex_point_one (M : ModuleCat.{0} ℤ) :
    IsZero ((normalizedSingularCochainComplex ℤ point M).X 1) := by
  have hz := isZero_normalizedSingularChainComplex_point_succ 0
  rw [ModuleCat.isZero_iff_subsingleton] at hz ⊢
  constructor
  intro a b
  change (normalizedSingularChains ℤ point).X 1 →ₗ[ℤ] M at a b
  refine LinearMap.ext fun w => ?_
  rw [@Subsingleton.elim _ hz w 0, map_zero, map_zero]

/-- The coboundary of a `0`-cochain `a` satisfies `(δa)[e] = a[d₀e] - a[d₁e]` on a `1`-simplex
`e`, i.e. it measures the change of `a` from start to end; in degree `0` May's sign is `+1`.
Catalogue: ht-def-singular-cochain-complex-2. -/
theorem normalizedSingularCochainComplex_d_zero_one (M : ModuleCat.{u} R)
    (a : (normalizedSingularChains R X).X 0 →ₗ[R] M) (e : (toSSet.obj X) _⦋1⦌) :
    (show (normalizedSingularChains R X).X 1 →ₗ[R] M from
        ((normalizedSingularCochainComplex R X M).d 0 1).hom a) (normalizedSimplexChain R X e) =
      a (normalizedSimplexChain R X ((toSSet.obj X).δ 0 e)) -
        a (normalizedSimplexChain R X ((toSSet.obj X).δ 1 e)) := by
  simp only [normalizedSingularCochainComplex, ChainComplex.homCochainComplex,
    Int.negOnePow_zero, Units.val_one, one_smul, ConcreteCategory.hom_ofHom,
    Fin.isValue, Nat.reduceAdd]
  change a (((normalizedSingularChains R X).d 1 0).hom (normalizedSimplexChain R X e)) = _
  rw [normalizedSingularChainComplex_d_one_zero R X e, map_sub]

/-- Adjointness of boundary and coboundary in lowest degree: `⟨δa, z ⊗ t⟩ = ⟨a, ∂z ⊗ t⟩` for a
`0`-cochain `a` and a `1`-chain `z ⊗ t`. Here `C_*(X; N) = C_*(X; R) ⊗ N` has boundary `∂ ⊗ id`,
and May's sign in degree `0` is `+1`.
Catalogue: ht-def-kronecker-pairing. -/
theorem singularKroneckerPairing_coboundary_zero (M N : ModuleCat.{u} R)
    (a : (normalizedSingularChains R X).X 0 →ₗ[R] M)
    (z : (normalizedSingularChains R X).X 1) (t : N) :
    singularKroneckerPairing R X M N 1 (((normalizedSingularCochainComplex R X M).d 0 1).hom a)
        (z ⊗ₜ[R] t) =
      singularKroneckerPairing R X M N 0 a
        (((normalizedSingularChains R X).d 1 0).hom z ⊗ₜ[R] t) := by
  simp only [normalizedSingularCochainComplex, singularKroneckerPairing,
    ChainComplex.homCochainComplex, Int.negOnePow_zero, Units.val_one,
    one_smul, ConcreteCategory.hom_ofHom,
    LinearMap.coe_rTensorHom, LinearMap.rTensor_tmul]
  rfl

/-- No sign enters the pairing in degree `1`: a cochain `a` and a chain `z ⊗ t` pair to
`a(z) ⊗ t`.
Catalogue: ht-def-kronecker-pairing. -/
theorem singularKroneckerPairing_one_tmul (M N : ModuleCat.{u} R)
    (a : (normalizedSingularChains R X).X 1 →ₗ[R] M)
    (z : (normalizedSingularChains R X).X 1) (t : N) :
    singularKroneckerPairing R X M N 1 a (z ⊗ₜ[R] t) = a z ⊗ₜ[R] t := by
  simp only [LinearMap.rTensor_tmul, LinearMap.coe_rTensorHom, singularKroneckerPairing]

/-- Degenerate case: there are no nonzero chains in negative degrees, so the pairing is zero
there.
Catalogue: ht-def-kronecker-pairing. -/
theorem singularKroneckerPairing_of_neg (M N : ModuleCat.{u} R) {m : ℤ} (hm : m < 0)
    (a : (normalizedSingularChains R X).X m →ₗ[R] M)
    (w : (normalizedSingularChains R X).X m ⊗[R] N) :
    singularKroneckerPairing R X M N m a w = 0 := by
  have hz : IsZero ((normalizedSingularChains R X).X m) := by
    refine HomologicalComplex.isZero_extend_X _ _ m fun i hi => ?_
    change ((i : ℕ) : ℤ) = m at hi
    omega
  rw [ModuleCat.isZero_iff_subsingleton] at hz
  have ha : a = 0 := by
    refine LinearMap.ext fun z => ?_
    simp only [@Subsingleton.elim _ hz z 0, map_zero]
  simp only [ha, LinearMap.zero_apply, map_zero]

/-- The cap product on a nondegenerate `(i+j)`-simplex `s`: the back `j`-face of `s`, tensored
with the value of `a` on the front `i`-face.
Catalogue: ht-con-cap-product-3. -/
theorem singularCapProduct_simplex (M : ModuleCat.{u} R) (i j : ℕ)
    (a : (normalizedSingularChains R X).X i →ₗ[R] M) (s : (toSSet.obj X) _⦋i + j⦌)
    (hs : s ∈ (toSSet.obj X).nonDegenerate (i + j)) :
    singularCapProduct R X M i j a (normalizedSimplexChain R X s) =
      normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := i + j) i j le_rfl).op s) ⊗ₜ[R]
        a (normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := i + j) 0 i (by omega)).op s)) := by
  -- The value on `s` prescribed by the definition, still as a function of the cochain.
  have hval := desc_normalizedSimplexChain R X
    (A := ModuleCat.of R (((normalizedSingularChains R X).X i →ₗ[R] M) →ₗ[R]
      ((normalizedSingularChains R X).X j ⊗[R] M)))
    (fun t => ModuleCat.ofHom <| LinearMap.toSpanSingleton R _ <|
      TensorProduct.mk R _ M (normalizedSimplexChain R X
          ((toSSet.obj X).map (SimplexCategory.subinterval (n := i + j) i j le_rfl).op t.1)) ∘ₗ
        LinearMap.applyₗ
          (normalizedSimplexChain R X ((toSSet.obj X).map
            (SimplexCategory.subinterval (n := i + j) 0 i (by omega)).op t.1)))
    s hs
  refine (congrArg (fun ψ : ((normalizedSingularChains R X).X i →ₗ[R] M) →ₗ[R]
      ((normalizedSingularChains R X).X j ⊗[R] M) => ψ a) hval).trans ?_
  simp only [ConcreteCategory.hom_ofHom, LinearMap.toSpanSingleton_apply,
    one_smul, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.applyₗ_apply_apply, TensorProduct.mk_apply]

/-- The unit `0`-cochain `1 ∈ C⁰(X; R)` acts trivially under the cap product, that is
`1 ∩ [e] = [e] ⊗ 1` for each singular `1`-simplex `e`, degenerate or not.
Catalogue: ht-con-cap-product-3. -/
theorem singularCapProduct_unitCochain (e : (toSSet.obj X) _⦋1⦌) :
    singularCapProduct R X (ModuleCat.of R R) 0 1
        (unitCochain R X) (normalizedSimplexChain R X (n := 0 + 1) e) =
      normalizedSimplexChain R X e ⊗ₜ[R]
        (1 : ModuleCat.of R R) := by
  by_cases he : e ∈ (toSSet.obj X).nonDegenerate 1
  swap
  · -- a degenerate simplex has zero chain, so both sides vanish
    have chain_zero : ∀ {k : ℕ} (w : (toSSet.obj X) _⦋k⦌),
        w ∉ (toSSet.obj X).nonDegenerate k → normalizedSimplexChain R X w = 0 := by
      intro k w hw
      have hdeg := (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).2 hw
      rw [normalizedSimplexChain,
        SSet.ιNormalizedChainComplex_eq_zero (R := ModuleCat.of R R) _ w hdeg,
        ModuleCat.hom_zero, LinearMap.zero_apply]
      exact map_zero _
    have hz : normalizedSimplexChain R X (n := 0 + 1) e = 0 := chain_zero e he
    simp only [hz, map_zero, TensorProduct.zero_tmul]
  · -- the back face is all of `e`, and the front face is a vertex, where the cochain is `1`
    have hback : SimplexCategory.subinterval (n := 0 + 1) 0 1 le_rfl = 𝟙 ⦋1⦌ := by
      ext i
      fin_cases i <;> rfl
    have hfront : (toSSet.obj X).map
        (SimplexCategory.subinterval (n := 0 + 1) 0 0 (by omega)).op e ∈
          SSet.nonDegenerate (toSSet.obj X) 0 := by
      rw [SSet.nondegenerate_zero]
      trivial
    rw [singularCapProduct_simplex R X _ 0 1 _ e he, hback, op_id, Functor.map_id_apply]
    congr 1
    exact desc_normalizedSimplexChain R X (n := 0) (fun _ => 𝟙 (ModuleCat.of R R)) _ hfront

/-- The cap product of a `1`-cochain with a `1`-simplex is supported at the end point:
`a ∩ [e] = [d₀e] ⊗ a[e]`, since the last vertex is the back `0`-face.
Catalogue: ht-con-cap-product-3. -/
theorem singularCapProduct_one_zero (M : ModuleCat.{u} R)
    (a : (normalizedSingularChains R X).X 1 →ₗ[R] M) (e : (toSSet.obj X) _⦋1⦌)
    (he : e ∈ (toSSet.obj X).nonDegenerate 1) :
    singularCapProduct R X M 1 0 a (normalizedSimplexChain R X (n := 1 + 0) e) =
      normalizedSimplexChain R X ((toSSet.obj X).δ 0 e) ⊗ₜ[R]
        a (normalizedSimplexChain R X e) := by
  have hfront : SimplexCategory.subinterval (n := 1 + 0) 0 1 (by omega) = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  have hback : SimplexCategory.subinterval (n := 1 + 0) 1 0 le_rfl = SimplexCategory.δ 0 := by
    ext i
    fin_cases i
    rfl
  rw [singularCapProduct_simplex R X M 1 0 a e he, hback, hfront, op_id, Functor.map_id_apply]
  rfl

/-- The topological `1`-simplex, used as a model of the interval. -/
noncomputable abbrev interval : TopCat.{0} :=
  SimplexCategory.toTop.{0}.obj ⦋1⦌

/-- The end point and the start point of the interval are distinct as singular `0`-simplices. -/
theorem δ_zero_idSimplex_ne_δ_one : (toSSet.obj interval).δ 0 (idSimplex 1) ≠
    (toSSet.obj interval).δ 1 (idSimplex 1) := by
  intro heq
  have hmaps : SimplexCategory.toTop.{0}.map (SimplexCategory.δ (n := 0) 0) ≫ 𝟙 interval =
      SimplexCategory.toTop.{0}.map (SimplexCategory.δ (n := 0) 1) ≫
        𝟙 interval := congrArg ULift.down heq
  -- evaluate both maps at the only vertex of the `0`-simplex
  have hpt := congrArg (fun ψ : SimplexCategory.toTop.{0}.obj ⦋0⦌ ⟶ interval =>
    (ψ (ULift.up (stdSimplex.vertex (S := ℝ) (0 : Fin 1)))).down) hmaps
  simp only [Category.comp_id] at hpt
  change stdSimplex.map
      (SimplexCategory.δ (n := 0) 0).toOrderHom (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) =
    stdSimplex.map
      (SimplexCategory.δ (n := 0) 1).toOrderHom (stdSimplex.vertex (S := ℝ) (0 : Fin 1)) at hpt
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at hpt
  exact absurd (stdSimplex.vertex_injective (S := ℝ) hpt) (by decide)

open Classical in
/-- The indicator cochain of `z` on the interval: among nondegenerate simplices it is `1` on `z`
and `0` elsewhere. -/
noncomputable def dualCochain {k : ℕ} (z : (toSSet.obj interval) _⦋k⦌) :
    (normalizedSingularChains ℤ interval).X (k : ℤ) →ₗ[ℤ] ModuleCat.of ℤ ℤ :=
  (Cofan.IsColimit.desc
      ((toSSet.obj interval).isColimitCofanNormalizedChainComplex (ModuleCat.of ℤ ℤ) k)
      fun w => if w.1 = z then 𝟙 (ModuleCat.of ℤ ℤ) else 0).hom ∘ₗ
    (((toSSet.obj interval).normalizedChainComplex
      (ModuleCat.of ℤ ℤ)).extendXIso ComplexShape.embeddingDownNatToInt
        (i := k) rfl).hom.hom

open Classical in
/-- Evaluation of `dualCochain z` at the chain of a nondegenerate simplex `w`. -/
theorem dualCochain_apply {k : ℕ} (z w : (toSSet.obj interval) _⦋k⦌)
    (hw : w ∈ (toSSet.obj interval).nonDegenerate k) :
    dualCochain z (normalizedSimplexChain ℤ interval w) = (if w = z then (1 : ℤ) else 0) := by
  have hval := desc_normalizedSimplexChain ℤ interval (A := ModuleCat.of ℤ ℤ)
    (fun t => if t.1 = z then 𝟙 (ModuleCat.of ℤ ℤ) else 0) w hw
  refine hval.trans ?_
  dsimp only
  split <;> rfl

/-- A computed value: the interval capped with its own dual `1`-cochain is the last vertex, and the
coefficient there is `1`. -/
theorem singularCapProduct_interval : TensorProduct.rid ℤ ℤ
    ((dualCochain ((toSSet.obj interval).δ 0 (idSimplex 1))).rTensor ℤ
      (singularCapProduct ℤ interval (ModuleCat.of ℤ ℤ) 1 0
        (dualCochain (idSimplex 1))
        (normalizedSimplexChain ℤ interval (n := 1 + 0)
          (idSimplex 1)))) = 1 := by
  have hedge := idSimplex_mem_nonDegenerate 1
  have hend : (toSSet.obj interval).δ 0 (idSimplex 1) ∈
      SSet.nonDegenerate (toSSet.obj interval) 0 := by
    rw [SSet.nondegenerate_zero]
    trivial
  rw [singularCapProduct_one_zero ℤ interval _ _ _ hedge, LinearMap.rTensor_tmul,
    dualCochain_apply _ _ hend, dualCochain_apply _ _ hedge]
  simp

/-- A computed value: the end point occurs in the boundary of the interval with coefficient `1`. -/
theorem normalizedSingularChainComplex_d_interval : dualCochain
    ((toSSet.obj interval).δ 0 (idSimplex 1))
    (((normalizedSingularChains ℤ interval).d 1 0).hom (normalizedSimplexChain ℤ interval
      (idSimplex 1))) = (1 : ℤ) := by
  have hvert : ∀ j, (toSSet.obj interval).δ j (idSimplex 1) ∈
      SSet.nonDegenerate (toSSet.obj interval) 0 := by
    intro j
    rw [SSet.nondegenerate_zero]
    trivial
  rw [normalizedSingularChainComplex_d_one_zero, map_sub, dualCochain_apply _ _ (hvert 0),
    dualCochain_apply _ _ (hvert 1), if_pos rfl, if_neg δ_zero_idSimplex_ne_δ_one.symm]
  exact sub_zero _

/-- How the cap product meets the boundary in the lowest degree: if `a` is a `0`-cochain and `e` a
nondegenerate `1`-simplex, then `∂(a ∩ e) = a ∩ ∂e - δa ∩ e`. -/
theorem d_singularCapProduct_zero_one (M : ModuleCat.{u} R)
    (a : (normalizedSingularChains R X).X ((0 : ℕ) : ℤ) →ₗ[R] M) (e : (toSSet.obj X) _⦋1⦌)
    (he : e ∈ (toSSet.obj X).nonDegenerate 1) :
    ((normalizedSingularChains R X).d 1 0).hom.rTensor M
        (singularCapProduct R X M 0 1 a (normalizedSimplexChain R X (n := 0 + 1) e)) =
      singularCapProduct R X M 0 0 a (((normalizedSingularChains R X).d 1 0).hom
          (normalizedSimplexChain R X e)) -
        singularCapProduct R X M 1 0
          (((normalizedSingularCochainComplex R X M).d 0 1).hom a)
          (normalizedSimplexChain R X (n := 1 + 0) e) := by
  -- the faces that occur: all of `e`, its start point, and all of a vertex
  have hwhole : SimplexCategory.subinterval (n := 0 + 1) 0 1 le_rfl = 𝟙 ⦋1⦌ := by
    ext i
    fin_cases i <;> rfl
  have hstart : SimplexCategory.subinterval (n := 0 + 1) 0 0 (by omega) =
      SimplexCategory.δ 1 := by
    ext i
    fin_cases i
    rfl
  have hpoint : SimplexCategory.subinterval (n := 0 + 0) 0 0 le_rfl = 𝟙 ⦋0⦌ := by
    ext i
    fin_cases i
    rfl
  have hvert : ∀ j, (toSSet.obj X).δ j e ∈ (toSSet.obj X).nonDegenerate (0 + 0) := by
    intro j
    rw [SSet.nondegenerate_zero]
    trivial
  rw [singularCapProduct_simplex R X M 0 1 a e he, LinearMap.rTensor_tmul, hwhole, hstart,
    op_id, Functor.map_id_apply,
    normalizedSingularChainComplex_d_one_zero, map_sub,
    singularCapProduct_simplex R X M 0 0 a _ (hvert 0),
    singularCapProduct_simplex R X M 0 0 a _ (hvert 1), hpoint, op_id, Functor.map_id_apply,
    Functor.map_id_apply]
  -- expand `δa ∩ e` on the right, then compare the terms
  refine Eq.trans ?_ (congrArg (fun w => _ - w)
    ((singularCapProduct_one_zero R X M _ e he).trans (congrArg (fun w => _ ⊗ₜ[R] w)
      (normalizedSingularCochainComplex_d_zero_one R X M a e)))).symm
  rw [TensorProduct.tmul_sub,
    TensorProduct.sub_tmul]
  simp only [SimplicialObject.δ]
  abel

/-- The topological `2`-simplex, used as a model of the triangle. -/
noncomputable abbrev triangle : TopCat.{0} :=
  SimplexCategory.toTop.{0}.obj ⦋2⦌

/-- The singular `1`-simplex of the triangle that runs from vertex `k` to vertex `k + 1`. -/
noncomputable def edge (k : ℕ) (hk : k + 1 ≤ 2) : (toSSet.obj triangle) _⦋1⦌ :=
  (toSSet.obj triangle).map (SimplexCategory.subinterval (n := 2) k 1 hk).op (idSimplex 2)

/-- Each edge of the triangle is nondegenerate, because it joins two different vertices. -/
theorem edge_mem_nonDegenerate (k : ℕ) (hk : k + 1 ≤ 2) :
    edge k hk ∈ (toSSet.obj triangle).nonDegenerate 1 := by
  rintro ⟨m, hm, s, t, ht⟩
  obtain rfl : m = 0 := by omega
  let r : SimplexCategory.toTop.{0}.obj ⦋0⦌ ⟶ triangle := t.down
  have hfac : SimplexCategory.toTop.{0}.map s ≫ t.down =
      SimplexCategory.toTop.{0}.map (SimplexCategory.subinterval (n := 2) k 1 hk) ≫ 𝟙 triangle :=
    congrArg ULift.down ht
  -- the factorization through a point still has to hit the vertices `k` and `k + 1`
  have hvert : ∀ j : Fin 2, r (ULift.up (stdSimplex.vertex (S := ℝ) (s.toOrderHom j))) =
      ULift.up (stdSimplex.vertex (S := ℝ) (⟨k + j.1, by omega⟩ : Fin 3)) := by
    intro j
    have hj := congrArg (fun ψ : SimplexCategory.toTop.{0}.obj ⦋1⦌ ⟶ triangle =>
      ψ (ULift.up (stdSimplex.vertex (S := ℝ) j))) hfac
    rw [← stdSimplex.map_vertex (S := ℝ) s.toOrderHom j]
    refine hj.trans (congrArg ULift.up ?_)
    refine (stdSimplex.map_vertex
      (S := ℝ) (SimplexCategory.subinterval (n := 2) k 1 hk).toOrderHom j).trans ?_
    congr 1
    ext
    simp [Nat.add_comm, SimplexCategory.mkHom, SimplexCategory.subinterval]
  have hends := (hvert 0).symm.trans ((congrArg (fun a => r
    (ULift.up (stdSimplex.vertex (S := ℝ) a))) (Subsingleton.elim (α := Fin 1) _ _)).trans
      (hvert 1))
  have hval := congrArg Fin.val
    (stdSimplex.vertex_injective (S := ℝ) (congrArg ULift.down hends))
  simp at hval

open Classical in
/-- The indicator `1`-cochain of `z` on the triangle: it is `1` on the edge `z` and `0` on every
other nondegenerate `1`-simplex. -/
noncomputable def edgeCochain (z : (toSSet.obj triangle) _⦋1⦌) :
    (normalizedSingularChains ℤ triangle).X ((1 : ℕ) : ℤ) →ₗ[ℤ]
      ModuleCat.of ℤ ℤ :=
  (Cofan.IsColimit.desc ((toSSet.obj triangle).isColimitCofanNormalizedChainComplex
      (ModuleCat.of ℤ ℤ) 1) fun w => if w.1 = z then 𝟙 (ModuleCat.of ℤ ℤ) else 0).hom ∘ₗ
    (((toSSet.obj triangle).normalizedChainComplex
      (ModuleCat.of ℤ ℤ)).extendXIso ComplexShape.embeddingDownNatToInt
        (i := 1) rfl).hom.hom

/-- The cochain of an edge evaluates to `1` on that edge. -/
theorem edgeCochain_self (k : ℕ) (hk : k + 1 ≤ 2) :
    edgeCochain (edge k hk) (normalizedSimplexChain ℤ triangle (edge k hk)) = (1 : ℤ) := by
  have hmem := edge_mem_nonDegenerate k hk
  refine (desc_normalizedSimplexChain ℤ triangle (A := ModuleCat.of ℤ ℤ) _ _ hmem).trans ?_
  dsimp only
  rw [if_pos rfl]
  rfl

/-- A computed value in bidegree `(1, 1)`: the triangle capped with the cochain of its front edge is
the back edge, with coefficient `1`.  A Koszul sign `(-1)^{pq}`, absent from the source, would turn
this into `-1`. -/
theorem singularCapProduct_triangle : TensorProduct.rid ℤ ℤ
    ((edgeCochain (edge 1 le_rfl)).rTensor ℤ
      (singularCapProduct ℤ triangle (ModuleCat.of ℤ ℤ) 1 1
        (edgeCochain (edge 0 one_le_two))
        (normalizedSimplexChain ℤ triangle (n := 1 + 1)
          (idSimplex 2)))) = 1 := by
  have hmem := idSimplex_mem_nonDegenerate 2
  rw [singularCapProduct_simplex ℤ triangle _ 1 1 _ _ hmem, LinearMap.rTensor_tmul]
  erw [edgeCochain_self 0 one_le_two,
    edgeCochain_self 1 le_rfl]
  simp

end NormalizedSingularSanity
end TopCat

namespace ComplexShape
namespace EmbeddingDownNatToIntSanity

open CategoryTheory Limits

/-- On indices the embedding is the inclusion `k ↦ k`, so the `k`-th term of a chain complex is
placed in degree `k`. -/
theorem embeddingDownNatToInt_f (k : ℕ) : embeddingDownNatToInt.f k = (k : ℤ) :=
  rfl

/-- The degrees reached by the embedding are exactly those that are at least `0`. -/
theorem range_embeddingDownNatToInt_f : Set.range embeddingDownNatToInt.f =
    Set.Ici (0 : ℤ) := by
  refine Set.Subset.antisymm ?_ fun d hd => ⟨d.toNat, Int.toNat_of_nonneg hd⟩
  rintro _ ⟨k, rfl⟩
  exact Int.natCast_nonneg k

/-- A negative degree is never the image of an index. -/
theorem embeddingDownNatToInt_f_ne_of_neg (d : ℤ) (hd : d < 0) (k : ℕ) :
    embeddingDownNatToInt.f k ≠ d := by
  intro hk
  change (k : ℤ) = d at hk
  omega

/-- Differentials are reflected by the embedding: the images of `m` and `n` are joined by a
differential in `ℤ` if and only if `m` and `n` are joined by one in `ℕ`, which means `m = n + 1`. -/
theorem embeddingDownNatToInt_rel_iff (m n : ℕ) :
    (down ℤ).Rel (embeddingDownNatToInt.f m) (embeddingDownNatToInt.f n) ↔ m = n + 1 := by
  change (n : ℤ) + 1 = (m : ℤ) ↔ m = n + 1
  constructor <;> intro h <;> omega

/-- Uniqueness: an embedding of the homological shape of `ℕ` into that of `ℤ` is a shift by a
constant, so the condition that `0` goes to `0` determines it. -/
theorem eq_embeddingDownNatToInt_f (φ : Embedding (down ℕ) (down ℤ)) (hφ : φ.f 0 = 0) :
    φ.f = embeddingDownNatToInt.f := by
  have step : ∀ k : ℕ, φ.f k + 1 = φ.f (k + 1) := by
    intro k
    have hrel : (down ℤ).Rel (φ.f (k + 1)) (φ.f k) :=
      φ.rel (show (down ℕ).Rel (k + 1) k from rfl)
    exact hrel
  funext m
  induction m with
  | zero => exact hφ
  | succ k ih =>
    rw [← step k, ih]
    rfl

/-- The reversal `k ↦ -k` does not underlie any embedding of homological shapes, because
differentials lower the degree in the source and in the target alike. -/
theorem not_exists_embedding_neg : ¬ ∃ φ : Embedding (down ℕ) (down ℤ),
    ∀ k : ℕ, φ.f k = -(k : ℤ) := by
  rintro ⟨φ, hφ⟩
  have hrel : (down ℤ).Rel (φ.f 1) (φ.f 0) := φ.rel (show (down ℕ).Rel 1 0 from rfl)
  change φ.f 0 + 1 = φ.f 1 at hrel
  have hzero := hφ 0
  have hone := hφ 1
  omega

variable {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : ChainComplex C ℕ)

/-- In every negative degree, extending a chain complex along the embedding gives a zero object. -/
theorem isZero_extend_embeddingDownNatToInt_X_of_neg (d : ℤ) (hd : d < 0) :
    IsZero ((K.extend embeddingDownNatToInt).X d) :=
  K.isZero_extend_X embeddingDownNatToInt d fun k => embeddingDownNatToInt_f_ne_of_neg d hd k

/-- In a degree `k ≥ 0`, extending a chain complex along the embedding does not change its term,
up to isomorphism. -/
theorem nonempty_extend_embeddingDownNatToInt_X_iso (k : ℕ) :
    Nonempty ((K.extend embeddingDownNatToInt).X k ≅ K.X k) :=
  ⟨K.extendXIso embeddingDownNatToInt rfl⟩

/-- Under the identifications of terms, the differential of the extension from degree `k + 1` to
degree `k` is that of the original chain complex. -/
theorem extend_embeddingDownNatToInt_d (k : ℕ) : (K.extend embeddingDownNatToInt).d
    ((k + 1 : ℕ) : ℤ) (k : ℤ) =
      (K.extendXIso embeddingDownNatToInt (i := k + 1) rfl).hom ≫
        K.d (k + 1) k ≫ (K.extendXIso embeddingDownNatToInt (i := k) rfl).inv :=
  K.extend_d_eq embeddingDownNatToInt rfl rfl

/-- Every differential of the extension that starts in degree `0` vanishes. -/
theorem extend_embeddingDownNatToInt_d_zero (d : ℤ) :
    (K.extend embeddingDownNatToInt).d 0 d = 0 := by
  refine K.extend_d_from_eq_zero embeddingDownNatToInt 0 d 0 rfl fun hnext => ?_
  exact Nat.succ_ne_zero ((down ℕ).next 0) hnext

/-- The normalized singular chains of a space, indexed by `ℤ` through the embedding, vanish in
negative degrees. -/
theorem isZero_normalizedSingularChainComplex_X_of_neg
    (A : Type u) [CommRing A] (Y : TopCat.{u}) (d : ℤ) (hd : d < 0) :
    IsZero ((TopCat.normalizedSingularChains A Y).X d) :=
  isZero_extend_embeddingDownNatToInt_X_of_neg _ d hd

end EmbeddingDownNatToIntSanity
end ComplexShape
