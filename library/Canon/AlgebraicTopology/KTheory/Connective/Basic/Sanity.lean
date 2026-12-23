import Canon.AlgebraicTopology.KTheory.Connective.Basic
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

open CategoryTheory MonoidalCategory Opposite FinBasedSet Simplicial
open scoped Quaternion

noncomputable section

namespace CategoryTheory.PermutativeCategory

variable {C : Type} [SmallCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)]

omit [SymmetricCategory C] in
/-- In a permutative topological category, post-composition `f ↦ f ≫ g` and whiskering
`f ↦ a ◁ f` are continuous. -/
theorem IsTopological.continuous_comp_whisker [IsTopological C] {a b c : C} (g : b ⟶ c) :
    (Continuous fun f : a ⟶ b => f ≫ g) ∧ Continuous fun f : b ⟶ c => a ◁ f := by
  refine ⟨(IsTopological.continuous_comp a b c).comp (continuous_id.prodMk continuous_const), ?_⟩
  simp_rw [← id_tensorHom]
  exact (IsTopological.continuous_tensorHom a a b c).comp (continuous_const.prodMk continuous_id)

/-- The arrow components `F(i ≤ j)_S` and the isomorphisms `ρ_{S,T}` of a simplex of `N C(A)` are
continuous functions of the simplex. -/
theorem nerve_coordinates_continuous {A : FinBasedSet} {k : ℕ} (i j : Fin (k + 1)) (hij : i ≤ j)
    (S T : Index A) (hST : Disjoint S.1 T.1) :
    (Continuous fun F : ComposableArrows (SumDiagram C A) k =>
      (⟨_, _, (F.map (homOfLE hij)).f S⟩ : Σ a b : C, a ⟶ b)) ∧
    Continuous fun F : ComposableArrows (SumDiagram C A) k =>
      (⟨_, _, ((F.obj i).ρ S T hST).hom⟩ : Σ a b : C, a ⟶ b) := by
  have hc : Continuous (nerveCoord (C := C) (A := A) (k := k)) := continuous_induced_dom
  exact ⟨((continuous_apply_apply _ S).comp (continuous_fst.comp hc) :
      Continuous fun F => (nerveCoord F).1 ⟨(i, j), hij⟩ S),
    ((continuous_apply_apply i _).comp (continuous_snd.comp hc) :
      Continuous fun F => (nerveCoord F).2 i ⟨(S, T), hST⟩)⟩

/-- Universal property of the topology of `N_k C(A)`: a family of simplices is continuous as soon
as all its arrow components and all the `ρ_{S,T}` of its vertices are. -/
theorem continuous_to_nerve {Y : Type} [TopologicalSpace Y] {A : FinBasedSet} {k : ℕ}
    (g : Y → ComposableArrows (SumDiagram C A) k)
    (harr : ∀ (i j : Fin (k + 1)) (h : i ≤ j) (S : Index A),
      Continuous fun y => (⟨_, _, ((g y).map (homOfLE h)).f S⟩ : Σ a b : C, a ⟶ b))
    (hρ : ∀ (i : Fin (k + 1)) (S T : Index A) (h : Disjoint S.1 T.1),
      Continuous fun y => (⟨_, _, (((g y).obj i).ρ S T h).hom⟩ : Σ a b : C, a ⟶ b)) :
    Continuous g :=
  continuous_induced_rng.2 (Continuous.prodMk
    (continuous_pi fun p => continuous_pi fun S => harr _ _ p.2 S)
    (continuous_pi fun i => continuous_pi fun q => hρ i _ _ q.2))

/-- The `k`-simplices of the diagonal `[k] ↦ N_k C(Sⁿ_k)` are the `k`-simplices of the nerve of
`C(Sⁿ_k)` (not those of another simplicial degree). -/
theorem diagSpace_obj (n k : ℕ) :
    ((diagSpace C n).obj (op ⦋k⦌) : Type) =
      ComposableArrows (SumDiagram C ((SSet.SymmetricSpectrum.sphereFinBased n).obj (op ⦋k⦌))) k :=
  rfl

variable [PermutativeCategory C]

/-- `N C(0₊)` is a point in every simplicial degree (the Γ-simplicial space is reduced). -/
theorem nerveSpace_plus_zero_subsingleton (k : ℕ) :
    Subsingleton ((nerveSpace C).obj (plus 0) _⦋k⦌) :=
  inferInstanceAs (Subsingleton ((nerve (SumDiagram C (plus 0))).obj (op ⦋k⦌)))

/-- The `k`-simplices of the `n`-th level of the Segal–May `K(C)` are the singular simplices
`Δᵏ → N_k C(Sⁿ_k)` of the topological nerve (not the discrete `k`-simplices of `N C(Sⁿ_k)`). -/
theorem segalMayKTheory_simplices_equiv (n k : ℕ) :
    Nonempty (((segalMayKTheory C).X n).obj (op ⦋k⦌) ≃
      ContinuousMap (stdSimplex ℝ (Fin (k + 1)))
        (((nerveSpace C).obj ((SSet.SymmetricSpectrum.sphereFinBased n).obj (op ⦋k⦌))).obj
          (op ⦋k⦌))) :=
  ⟨TopCat.toSSetObjEquiv _ _⟩

/-- `fromDiscrete` sends every `k`-simplex `x` of Segal's discrete `K(C)ₙ` to the constant
singular simplex `Δᵏ → N_k C(Sⁿ_k)` at `x`. -/
theorem fromDiscrete_apply (n k : ℕ) (x : (kTheoryLevel C n).obj (op ⦋k⦌)) :
    TopCat.toSSetObjEquiv
        (((nerveSpace C).obj ((SSet.SymmetricSpectrum.sphereFinBased n).obj (op ⦋k⦌))).obj
          (op ⦋k⦌)) (op ⦋k⦌) (((fromDiscrete C).app n).app (op ⦋k⦌) x) =
      ContinuousMap.const _ (show ((nerveSpace C).obj
        ((SSet.SymmetricSpectrum.sphereFinBased n).obj (op ⦋k⦌))).obj (op ⦋k⦌) from x) :=
  rfl

/-- `fromDiscrete` is injective on the simplices of every level: distinct discrete simplices give
distinct constant singular simplices. -/
theorem fromDiscrete_injective (n k : ℕ) :
    Function.Injective (((fromDiscrete C).app n).app (op ⦋k⦌)) := by
  intro x y h
  have h' := (fromDiscrete_apply n k x).symm.trans
    ((congrArg (TopCat.toSSetObjEquiv _ (op ⦋k⦌)) h).trans (fromDiscrete_apply n k y))
  obtain ⟨p⟩ : Nonempty (stdSimplex ℝ (Fin (k + 1))) := inferInstance
  exact congrArg (fun f => f p) h'

/-- The structure maps of `K(C)` restrict on the discrete simplices to Segal's
`σ(x, t) = C(σ(−, t))_* x`: `σₙ ∘ (fromDiscrete × Δ[1]) = fromDiscrete ∘ σₙ^{Segal}`. With
`fromDiscrete_injective`, this rules out a null `σₙ` whenever Segal's `σₙ` is not null. -/
theorem segalMayKTheory_σ_fromDiscrete (n : ℕ) :
    ((fromDiscrete C).app n ▷ Δ[1]) ≫ (segalMayKTheory C).σ n =
      (kTheory C).σ n ≫ (fromDiscrete C).app (n + 1) :=
  ((fromDiscrete C).σ n).symm

/-- The `Σₙ`-action of `K(C)` restricts on the discrete simplices to the action of Segal's
`K(C)` through the coordinate permutations of `Sⁿ`. -/
theorem segalMayKTheory_act_fromDiscrete (n : ℕ) (γ : Equiv.Perm (Fin n)) :
    (fromDiscrete C).app n ≫ ((segalMayKTheory C).act n γ).hom =
      ((kTheory C).act n γ).hom ≫ (fromDiscrete C).app n :=
  ((fromDiscrete C).act n γ).symm

end CategoryTheory.PermutativeCategory

namespace Matrix.InvertibleMatrices

/-- Agreement with Mathlib: the invertible `n × n` matrices are `Matrix.GeneralLinearGroup`,
`(Matrix (Fin n) (Fin n) 𝕜)ˣ`, by an equivalence that keeps the underlying matrix. -/
theorem exists_equiv_generalLinearGroup (𝕜 : Type) [Ring 𝕜] (n : ℕ) :
    ∃ e : InvertibleMatrices 𝕜 n n ≃ Matrix.GeneralLinearGroup (Fin n) 𝕜,
      ∀ A, ((e A : Matrix.GeneralLinearGroup (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) = A.1 :=
  ⟨{ toFun A := ⟨A.1, Classical.choose A.2, (Classical.choose_spec A.2).1,
        (Classical.choose_spec A.2).2⟩
     invFun U := ⟨U.val, U.inv, U.val_inv, U.inv_val⟩
     left_inv _ := rfl
     right_inv _ := Units.ext rfl }, fun _ => rfl⟩

/-- Over an IBN ring (`ℝ`, `ℂ`, `ℍ`) there is no invertible `m × n` matrix for `n ≠ m`. -/
theorem isEmpty {𝕜 : Type} [Ring 𝕜] [InvariantBasisNumber 𝕜] {n m : ℕ} (h : n ≠ m) :
    IsEmpty (InvertibleMatrices 𝕜 n m) := by
  refine ⟨fun A => h ?_⟩
  obtain ⟨B, h1, h2⟩ := A.2
  have := Matrix.square_of_invertible _ _ h1 h2
  rw [Fintype.card_fin, Fintype.card_fin] at this
  exact this.symm

end Matrix.InvertibleMatrices

namespace CategoryTheory.PermutativeCategory.GeneralLinearCategory

variable {𝕜 : Type} [Ring 𝕜] [TopologicalSpace 𝕜] (G : GeneralLinearCategory 𝕜)

/-- The unit object `0` of `GL(𝕜)` is the zero-dimensional space `𝕜⁰`. -/
theorem dim_unit : G.dim (𝟙_ G.Obj) = 0 := by
  have h := G.dim_tensor (𝟙_ G.Obj) (𝟙_ G.Obj)
  rw [PermutativeCategory.unit_tensor] at h
  omega

/-- Identity morphisms of `GL(𝕜)` are identity matrices. -/
theorem homEquiv_id (a : G.Obj) : (G.homEquiv a a (𝟙 a)).1 = 1 := by
  obtain ⟨B, -, hBA⟩ := (G.homEquiv a a (𝟙 a)).2
  have h := G.comp_apply a a a (𝟙 a) (𝟙 a)
  rw [Category.id_comp] at h
  calc (G.homEquiv a a (𝟙 a)).1 = (B * (G.homEquiv a a (𝟙 a)).1) * (G.homEquiv a a (𝟙 a)).1 := by
        rw [hBA, Matrix.one_mul]
    _ = 1 := by rw [Matrix.mul_assoc, ← h, hBA]

/-- Over an IBN ring (`ℝ`, `ℂ`, `ℍ`) there are no morphisms `𝕜ᵐ ⟶ 𝕜ⁿ` of `GL(𝕜)` for `m ≠ n`. -/
theorem isEmpty_hom [InvariantBasisNumber 𝕜] (a b : G.Obj) (h : G.dim a ≠ G.dim b) :
    IsEmpty (a ⟶ b) :=
  ⟨fun f => (Matrix.InvertibleMatrices.isEmpty h).false (G.homEquiv a b f)⟩

namespace GLObj

variable {𝕜 : Type} [Ring 𝕜]

/-- Composition in `GL(𝕜)` is the matrix product `g · f`. -/
@[simp] theorem comp_val {a b c : GLObj 𝕜} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = g.1 * f.1 := rfl

/-- The identity morphisms of `GL(𝕜)` are identity matrices. -/
@[simp] theorem id_val (a : GLObj 𝕜) : (𝟙 a : a ⟶ a).1 = 1 := rfl

/-- The sum `f ⊕ g` in `GL(𝕜)` is the block sum `diag(f, g)`. -/
@[simp] theorem tensorHom_val {a b c d : GLObj 𝕜} (f : a ⟶ b) (g : c ⟶ d) :
    (f ⊗ₘ g).1 = bsum (dim_sum b d).symm (dim_sum a c).symm f.1 g.1 := rfl

end GLObj

end CategoryTheory.PermutativeCategory.GeneralLinearCategory

open CategoryTheory.PermutativeCategory CategoryTheory.PermutativeCategory.GeneralLinearCategory
  Quaternion SSet.SymmetricSpectrum

/-- The scalar matrix `-1`. -/
private theorem diagonal_neg_one {R : Type} [Ring R] (n : ℕ) :
    (Matrix.diagonal fun _ : Fin n => (-1 : R)) = -1 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_neg]

/-- A scalar `c` with two-sided inverse `d` gives the automorphism `diag(c, …, c)` of
an object of `GL(𝕜)`. -/
private def scalarHom {𝕜 : Type} [Ring 𝕜] (a : GLObj 𝕜) (c d : 𝕜) (hcd : c * d = 1)
    (hdc : d * c = 1) : a ⟶ a :=
  ⟨Matrix.diagonal fun _ => c, Matrix.diagonal fun _ => d,
    by rw [Matrix.diagonal_mul_diagonal, hcd, Matrix.diagonal_one],
    by rw [Matrix.diagonal_mul_diagonal, hdc, Matrix.diagonal_one]⟩

/-- In `ku`, every object `ℂⁿ` of `GL(ℂ)` has an automorphism whose square is `-1` (namely `i`). -/
theorem ConnectiveComplexKTheory.exists_sq_eq_neg_one (a : GLObj ℂ) :
    ∃ f : a ⟶ a, (f ≫ f).1 = -1 := by
  refine ⟨scalarHom a Complex.I (-Complex.I) (by simp only [mul_neg, Complex.I_mul_I, neg_neg])
    (by simp only [neg_mul, Complex.I_mul_I, neg_neg]), ?_⟩
  rw [GLObj.comp_val]
  change Matrix.diagonal _ * Matrix.diagonal _ = _
  rw [Matrix.diagonal_mul_diagonal, Complex.I_mul_I, diagonal_neg_one]

/-- In `ku`, the structure maps restrict on the discrete simplices to Segal's `σ(−, t)` for the
discrete category underlying `GL(ℂ)` (so `ku` is not the null-`σ` spectrum on its levels). -/
theorem ConnectiveComplexKTheory.σ_fromDiscrete (n : ℕ) :
    ((fromDiscrete (GLObj ℂ)).app n ▷ Δ[1]) ≫ connectiveComplexKTheory.σ n =
      (kTheory (GLObj ℂ)).σ n ≫ (fromDiscrete (GLObj ℂ)).app (n + 1) :=
  segalMayKTheory_σ_fromDiscrete n

/-- In `ko`, no automorphism of an odd-dimensional object `ℝ^{2m+1}` of `GL(ℝ)` squares to
`-1`. -/
theorem ConnectiveRealKTheory.sq_ne_neg_one (a : GLObj ℝ) (ha : Odd a.dim) (f : a ⟶ a) :
    (f ≫ f).1 ≠ -1 := by
  intro h
  rw [GLObj.comp_val] at h
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, ha.neg_one_pow] at hd
  nlinarith [sq_nonneg f.1.det]

/-- In `ko`, automorphisms of a real line commute (`GL₁(ℝ)` is abelian). -/
theorem ConnectiveRealKTheory.end_comm (a : GLObj ℝ) (ha : a.dim = 1) (f g : a ⟶ a) :
    f ≫ g = g ≫ f := by
  apply GLObj.hom_ext
  rw [GLObj.comp_val, GLObj.comp_val]
  have : Subsingleton (Fin a.dim) := ⟨fun x y => Fin.ext (by omega)⟩
  ext i j
  obtain rfl := Subsingleton.elim i j
  simp only [Matrix.mul_apply, Fintype.sum_subsingleton _ i, mul_comm]

/-- In `ko`, the structure maps restrict on the discrete simplices to Segal's `σ(−, t)` for the
discrete category underlying `GL(ℝ)`. -/
theorem ConnectiveRealKTheory.σ_fromDiscrete (n : ℕ) :
    ((fromDiscrete (GLObj ℝ)).app n ▷ Δ[1]) ≫ connectiveRealKTheory.σ n =
      (kTheory (GLObj ℝ)).σ n ≫ (fromDiscrete (GLObj ℝ)).app (n + 1) :=
  segalMayKTheory_σ_fromDiscrete n

/-- In `ksp`, every object `ℍⁿ` of `GL(ℍ)` has the quaternionic scalar automorphism
`diag(i, …, i)`: the hom-spaces of `GL(ℍ)` are quaternionic matrices. -/
theorem ConnectiveQuaternionicKTheory.exists_hom_diagonal_i (a : GLObj ℍ) :
    ∃ f : a ⟶ a, f.1 = Matrix.diagonal fun _ => (⟨0, 1, 0, 0⟩ : ℍ) := by
  obtain ⟨qi, hqi⟩ : ∃ q : ℍ, q = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  have hi : qi ≠ 0 := by
    subst hqi
    intro e
    have e' := congrArg QuaternionAlgebra.imI e
    norm_num at e'
  exact ⟨scalarHom a qi qi⁻¹ (mul_inv_cancel₀ hi) (inv_mul_cancel₀ hi), by subst hqi; rfl⟩

/-- The quaternion units `i`, `j`. -/
private def qI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def qJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private theorem qI_coords : qI.re = 0 ∧ qI.imI = 1 ∧ qI.imJ = 0 ∧ qI.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem qJ_coords : qJ.re = 0 ∧ qJ.imI = 0 ∧ qJ.imJ = 1 ∧ qJ.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩
private theorem qI_inv : qI * -qI = 1 ∧ -qI * qI = 1 := by
  constructor <;> ext <;>
    simp only [qI_coords, re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg,
      re_one, imI_one, imJ_one, imK_one] <;> norm_num
private theorem qJ_inv : qJ * -qJ = 1 ∧ -qJ * qJ = 1 := by
  constructor <;> ext <;>
    simp only [qJ_coords, re_mul, imI_mul, imJ_mul, imK_mul, re_neg, imI_neg, imJ_neg, imK_neg,
      re_one, imI_one, imJ_one, imK_one] <;> norm_num
private theorem qJ_mul_qI_ne : qJ * qI ≠ qI * qJ := by
  intro h
  have := congrArg (fun q : ℍ[ℝ] => q.imK) h
  simp only [imK_mul, qI_coords, qJ_coords] at this
  norm_num at this

/-- In `ksp`, a nonzero quaternionic space `ℍⁿ` has non-commuting automorphisms: the scalars
`i` and `j` (`ji = -k ≠ k = ij`). -/
theorem ConnectiveQuaternionicKTheory.exists_not_commute (a : GLObj ℍ) (ha : a.dim ≠ 0) :
    ∃ f g : a ⟶ a, f ≫ g ≠ g ≫ f := by
  refine ⟨scalarHom a _ _ qI_inv.1 qI_inv.2, scalarHom a _ _ qJ_inv.1 qJ_inv.2,
    fun h => qJ_mul_qI_ne ?_⟩
  have h2 := congrArg Subtype.val h
  rw [GLObj.comp_val, GLObj.comp_val] at h2
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _ at h2
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal] at h2
  have h3 := congrFun (congrFun h2 ⟨0, Nat.pos_of_ne_zero ha⟩) ⟨0, Nat.pos_of_ne_zero ha⟩
  simpa only [Matrix.diagonal_apply_eq] using h3

/-- In `ksp`, the structure maps restrict on the discrete simplices to Segal's `σ(−, t)` for the
discrete category underlying `GL(ℍ)`. -/
theorem ConnectiveQuaternionicKTheory.σ_fromDiscrete (n : ℕ) :
    ((fromDiscrete (GLObj ℍ)).app n ▷ Δ[1]) ≫ connectiveQuaternionicKTheory.σ n =
      (kTheory (GLObj ℍ)).σ n ≫ (fromDiscrete (GLObj ℍ)).app (n + 1) :=
  segalMayKTheory_σ_fromDiscrete n

namespace CategoryTheory.PermutativeCategory

open Limits CartesianMonoidalCategory _root_.CategoryTheory.SimplicialObject SimplexCategory

/-- A simplicial space with subsingleton levels has subsingleton geometric realization: every
point `|x, u|` is the vertex `|x₀, ∗|` of the unique vertex. -/
theorem realization_subsingleton_of_levels (Z : SimplicialObject TopCat.{0})
    (h : ∀ n : SimplexCategoryᵒᵖ, Subsingleton (Z.obj n)) :
    Subsingleton (geometricRealization.obj Z) := by
  let F := (realizationBifunctor (𝟭 SimplexCategory)).obj Z
  have hsub : ∀ {X : TopCat.{0}} (n : SimplexCategoryᵒᵖ) (f g : X ⟶ Z.obj n), f = g :=
    fun n f g => TopCat.hom_ext (ContinuousMap.ext fun x => (h n).elim _ _)
  have key2 (n : SimplexCategory) : ∃ k, coend.ι F n = k ≫ realizationιZero Z := by
    let a := Z.map (SimplexCategory.const ⦋0⦌ n 0).op
    let b := Z.map (SimplexCategory.const n ⦋0⦌ 0).op
    refine ⟨a ▷ toTop.obj n ≫ fst _ _, ?_⟩
    have c := coend.condition F (SimplexCategory.const n ⦋0⦌ 0)
    change b ▷ toTop.obj n ≫ coend.ι F n =
      Z _⦋0⦌ ◁ toTop.map (SimplexCategory.const n ⦋0⦌ 0) ≫ coend.ι F ⦋0⦌ at c
    have e1 : a ▷ toTop.obj n ≫ b ▷ toTop.obj n = 𝟙 _ := by
      rw [← comp_whiskerRight, hsub _ (a ≫ b) (𝟙 _), id_whiskerRight]
    have e2 : Z _⦋0⦌ ◁ toTop.map (SimplexCategory.const n ⦋0⦌ 0) =
        fst _ _ ≫ lift (𝟙 _) (TopCat.ofHom (ContinuousMap.const _ default)) := by
      ext : 1
      · rfl
      · exact TopCat.hom_ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    have step : (a ▷ toTop.obj n ≫ b ▷ toTop.obj n) ≫ coend.ι F n =
        (a ▷ toTop.obj n ≫ fst _ _) ≫ realizationιZero Z := by
      refine (Category.assoc _ _ _).trans ?_
      rw [c, e2, realizationιZero]
      simp only [Category.assoc]
      rfl
    erw [e1, Category.id_comp] at step
    exact step
  let P : TopCat.{0} := @TopCat.of Prop ⊤
  let f : geometricRealization.obj Z ⟶ P :=
    @TopCat.ofHom _ _ _ ⊤
      (@ContinuousMap.mk _ _ _ ⊤ (fun p => p ∈ Set.range (realizationιZero Z)) continuous_top)
  let g : geometricRealization.obj Z ⟶ P :=
    @TopCat.ofHom _ _ _ ⊤ (@ContinuousMap.mk _ _ _ ⊤ (fun _ => True) continuous_top)
  have hfg : f = g := by
    refine coend.hom_ext fun n => ?_
    obtain ⟨k, hk⟩ := key2 n
    have e : realizationιZero Z ≫ f = realizationιZero Z ≫ g :=
      TopCat.hom_ext (@ContinuousMap.ext _ _ _ ⊤ _ _ fun x =>
        propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩)
    erw [hk, Category.assoc, Category.assoc, e]
    exact (Category.assoc _ _ _).symm
  refine ⟨fun p q => ?_⟩
  have hp : p ∈ Set.range (realizationιZero Z) := by
    exact of_eq_true (ConcreteCategory.congr_hom hfg p)
  have hq : q ∈ Set.range (realizationιZero Z) := by
    exact of_eq_true (ConcreteCategory.congr_hom hfg q)
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨y, rfl⟩ := hq
  rw [(h _).elim x y]

/-- The discrete topology on the hom-sets of the one-object category. -/
instance homTopUnit (a b : DiscretePermutative Unit) : TopologicalSpace (a ⟶ b) := ⊥

instance (a b : DiscretePermutative Unit) : DiscreteTopology (a ⟶ b) := ⟨rfl⟩

/-- The one-object category is a permutative topological category. -/
instance isTopologicalUnit : IsTopological (DiscretePermutative Unit) where
  continuous_comp _ _ _ := continuous_of_discreteTopology
  continuous_tensorHom _ _ _ _ := continuous_of_discreteTopology

instance : Subsingleton (DiscretePermutative Unit) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩

instance (A : FinBasedSet) : Subsingleton (SumDiagram (DiscretePermutative Unit) A) :=
  ⟨fun X Y => by
    obtain ⟨X, ρ, hX, hρ, c, a⟩ := X
    obtain ⟨Y, σ, hY, hσ, c', a'⟩ := Y
    obtain rfl : X = Y := funext fun _ => Subsingleton.elim _ _
    obtain rfl : ρ = σ := funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (Subsingleton.elim _ _)
    rfl⟩

instance (A : FinBasedSet) (X Y : SumDiagram (DiscretePermutative Unit) A) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun _ _ => SumDiagram.Hom.ext (funext fun _ => Subsingleton.elim _ _)⟩

instance (A : FinBasedSet) (k : ℕ) :
    Subsingleton (ComposableArrows (SumDiagram (DiscretePermutative Unit) A) k) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- For the one-object category, `|[k] ↦ N_k C(Sⁿ_k)|` is a subsingleton. -/
theorem levelSpace_unit_subsingleton (n : ℕ) :
    Subsingleton (levelSpace (DiscretePermutative Unit) n) :=
  realization_subsingleton_of_levels _ fun m =>
    inferInstanceAs (Subsingleton (ComposableArrows (SumDiagram (DiscretePermutative Unit)
      ((SSet.SymmetricSpectrum.sphereFinBased n).obj m)) m.unop.len))

/-- `Sing Y` of a subsingleton space has subsingleton simplices. -/
theorem sing_subsingleton {Y : TopCat.{0}} [Subsingleton Y] (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj Y).obj k) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv Y k).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- Maps into `Sing Y` of a subsingleton space agree. -/
theorem sing_hom_ext {Y : TopCat.{0}} [Subsingleton Y] {A : SSet.{0}}
    (f g : A ⟶ TopCat.toSSet.obj Y) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ =>
    (sing_subsingleton k).elim _ _)

/-- The degenerate Segal–May K-theory spectrum: `K(C)` of the one-object, one-morphism
permutative category `C = DiscretePermutative Unit`. This is a degenerate example, not `ku`. -/
def segalMayKTheoryUnit : SSet.SymmetricSpectrum.{0} :=
  segalMayKTheory (DiscretePermutative Unit)

/-- Degenerate case: every level of `K(∗)` is a point in every simplicial degree, since each
`N_k ∗(Sⁿ_k)` is a point. -/
theorem segalMayKTheoryUnit_subsingleton (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((segalMayKTheoryUnit.X n).obj k) :=
  have : Subsingleton (((nerveSpace (DiscretePermutative Unit)).obj
      ((SSet.SymmetricSpectrum.sphereFinBased n).obj k)).obj k) :=
    inferInstanceAs (Subsingleton (ComposableArrows (SumDiagram (DiscretePermutative Unit)
      ((SSet.SymmetricSpectrum.sphereFinBased n).obj k)) k.unop.len))
  sing_subsingleton (Y := ((nerveSpace (DiscretePermutative Unit)).obj
    ((SSet.SymmetricSpectrum.sphereFinBased n).obj k)).obj k) k

end CategoryTheory.PermutativeCategory

namespace CategoryTheory.PermutativeCategory.GeneralLinearCategory

open CategoryTheory.PermutativeCategory

/-- The complex general linear category `GL(ℂ)` of Bruner–Rognes, Example 2.33, is a permutative
topological category: the product and the block sum `diag(f, g)` of invertible complex matrices
are continuous for the subspace topologies of the matrix spaces `ℂ^{m×n}`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Example 2.33. -/
theorem glComplex_isTopological : IsTopological (GLObj ℂ) := inferInstance

/-- The permutative topological category `GL(ℂ)` of Bruner–Rognes, Example 2.33: objects `ℂⁿ`,
one for each `n : ℕ`, hom-spaces the invertible complex matrices, `⊕` the block sum and the
symmetry the block swap; `ku = K(GL(ℂ))`.
See more: Bruner–Rognes, The Adams spectral sequence for topological modular forms, Example 2.33. -/
def glComplex : GeneralLinearCategory ℂ := gl ℂ

/-- `GL(ℂ)` is not degenerate: it has an object of every dimension `n`, and its automorphisms of
`ℂ¹` include the scalar `2`, which is not the identity. -/
theorem glComplex_nondegenerate :
    (∀ n : ℕ, ∃ a : glComplex.Obj, glComplex.dim a = n) ∧
      ∃ f : (GLObj.ofDim 1 : GLObj ℂ) ⟶ GLObj.ofDim 1, f ≠ 𝟙 _ := by
  refine ⟨fun n => ⟨glComplex.dim.symm n, glComplex.dim.apply_symm_apply n⟩, ?_⟩
  refine ⟨⟨(2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), (2⁻¹ : ℂ) • 1, ?_, ?_⟩, fun h => ?_⟩
  · change (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((2⁻¹ : ℂ) • 1) = 1
    rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ two_ne_zero, one_smul]
  · change (2⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((2 : ℂ) • 1) = 1
    rw [smul_mul_smul_comm, Matrix.mul_one, inv_mul_cancel₀ two_ne_zero, one_smul]
  · have h2 : (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := congrArg Subtype.val h
    have := congrFun (congrFun h2 0) 0
    norm_num at this

end CategoryTheory.PermutativeCategory.GeneralLinearCategory

