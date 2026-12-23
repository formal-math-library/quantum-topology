/-
Tests for trigonometric r-matrices of Belavin–Drinfeld triples.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric
import Canon.Lemmas.Lie.BasisRootBase
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.Sl2TraceForm
import Canon.Lemmas.Lie.SpectralYangBaxter.Trigonometric
import Canon.Lemmas.Lie.TrigonometricRMatrix.Classification
import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRootUnique
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Casimir
import Canon.Lemmas.Lie.TrigonometricRMatrix.TwistedSolution
import Canon.Lemmas.Lie.TrigonometricRMatrix.TypeATwoHighest
import Canon.Lemmas.Lie.TwistedRMatrix.SlThreeTwist
import Canon.Lemmas.Lie.TypeATwoRoots
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for `Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric`

The example is `sl₂` over the complex numbers with the trace form, the positive root `α`, the
extended labels `α` and `-α`, the triple `α ↦ -α` and the automorphism exchanging `e` and `f`: the
Coxeter number is `2`, the graded Casimir tensors are `h ⊗ h / 2` and `e ⊗ f + f ⊗ e`, and the
r-matrix is
`h ⊗ h / 4 + (exp u - 1)⁻¹ (h ⊗ h / 2 + exp (u / 2) (e ⊗ f + f ⊗ e)) +
(exp (-u / 2) - exp (u / 2)) f ⊗ f`.

In type `A₂` the triple `α₁ ↦ α₀ ↦ -(α₀ + α₁)` shows the iterates `ϑ`, `ϑ²` at the root `α₁` and
the weights `exp (∓ 2 u / h)` at the root `α₁ + α₀` of degree two.

For the source's data the graded tensors are the components of the Casimir tensor and the r-matrix
is a nondegenerate trigonometric solution, in general and in the example.

The source's solutions of twisted diagrams are left out: the traceless matrices of size three have a
solution that is not equivalent to the r-matrix of any triple.
-/

noncomputable section

open LieModule hiding traceForm
open Module TensorProduct

namespace LieAlgebra.BelavinDrinfeld.TrigonometricSanity

open SpecialLinear Sl2Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra of the example. -/
abbrev g₂ : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The base of the positive root. -/
abbrev base₂ : (IsKilling.rootSystem (cartan ℂ)).Base := (basis ℂ).base

/-- The label of the simple root. -/
def s₀ : base₂.support := (basis ℂ).baseSupportEquiv ()

/-- The highest root. -/
abbrev top₂ : (cartan ℂ).root := s₀.1

/-- The simple root as a linear form. -/
abbrev root₂ : Dual ℂ (cartan ℂ) := (IsKilling.rootSystem (cartan ℂ)).root top₂

/-! ## Roots and labels -/

/-- The simple root is the root of the Chevalley generator. -/
theorem root₂_eq : root₂ = (basis ℂ).baseSupp () := (basis ℂ).coe_baseSupportEquiv_apply ()

/-- The only simple label. -/
theorem label_eq (s : base₂.support) : s = s₀ := by
  obtain ⟨i, rfl⟩ := (basis ℂ).baseSupportEquiv.surjective s
  rfl

/-- The coroot in the Cartan subalgebra is `h`. -/
theorem hCartan_eq : hCartan ℂ = (basis ℂ).h' () := rfl

/-- The value of the root at `h`. -/
theorem root₂_hCartan : root₂ (hCartan ℂ) = 2 := by
  rw [root₂_eq, hCartan_eq, Basis.baseSupp_apply_h']
  norm_num [basis]

/-- A linear form on the Cartan subalgebra is fixed by its value at `h`. -/
theorem form_ext {φ ψ : Dual ℂ (cartan ℂ)} (h : φ (hCartan ℂ) = ψ (hCartan ℂ)) : φ = ψ := by
  refine LinearMap.ext fun x => ?_
  rw [eq_smul_hCartan ℂ x, map_smul, map_smul, h]

/-- The two roots and their heights. -/
theorem root_cases (β : (cartan ℂ).root) :
    (β = top₂ ∧ (IsKilling.rootSystem (cartan ℂ)).root β = root₂ ∧ base₂.height β = 1) ∨
      ((IsKilling.rootSystem (cartan ℂ)).root β = -root₂ ∧ base₂.height β = -1) := by
  rcases root_apply_hCartan ℂ β with h | h
  · have hr : (IsKilling.rootSystem (cartan ℂ)).root β = root₂ :=
      form_ext (h.trans root₂_hCartan.symm)
    have hβ : β = top₂ := (IsKilling.rootSystem (cartan ℂ)).root.injective hr
    exact Or.inl ⟨hβ, hr, hβ ▸ RootPairing.Base.height_one_of_mem_support s₀.2⟩
  · have hr : (IsKilling.rootSystem (cartan ℂ)).root β = -root₂ :=
      form_ext (h.trans (by rw [LinearMap.neg_apply, root₂_hCartan]))
    refine Or.inr ⟨hr, ?_⟩
    obtain ⟨f, -, -, hf⟩ := base₂.exists_root_eq_sum_int β
    have hsupp : base₂.support = {top₂} := Finset.eq_singleton_iff_unique_mem.2
      ⟨s₀.2, fun x hx => congrArg Subtype.val (label_eq ⟨x, hx⟩)⟩
    rw [RootPairing.Base.height_eq_sum hf, hsupp, Finset.sum_singleton]
    rw [hsupp, Finset.sum_singleton, hr] at hf
    have h2 := LinearMap.congr_fun hf (hCartan ℂ)
    rw [LinearMap.neg_apply, LinearMap.smul_apply, root₂_hCartan, zsmul_eq_mul] at h2
    have h3 : (f top₂ : ℂ) = ((-1 : ℤ) : ℂ) := by push_cast; linear_combination -h2 / 2
    exact Int.cast_injective h3

/-- The highest root has height one, so the Coxeter number is two. -/
theorem height_top : base₂.height top₂ = 1 :=
  RootPairing.Base.height_one_of_mem_support s₀.2

/-- The positive root is the highest root. -/
theorem top₂_highest (β : (cartan ℂ).root) : base₂.height β ≤ base₂.height top₂ := by
  rcases root_cases β with ⟨-, -, h⟩ | ⟨-, h⟩ <;> rw [h, height_top]
  norm_num

/-- The extended labels. -/
abbrev labels : Option base₂.support → Dual ℂ (cartan ℂ) :=
  extendedSimpleRoot base₂ top₂ top₂_highest

/-- The values of the extended labels at `h`. -/
theorem labels_values :
    labels (some s₀) = root₂ ∧ labels none = -root₂ ∧
      labels (some s₀) (hCartan ℂ) = 2 ∧ labels none (hCartan ℂ) = -2 := by
  refine ⟨rfl, rfl, root₂_hCartan, ?_⟩
  change (-root₂) (hCartan ℂ) = -2
  rw [LinearMap.neg_apply, root₂_hCartan]

/-- There is one root of greatest height, so the labels depend on the base alone. -/
theorem highest_unique {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {b : (IsKilling.rootSystem H).Base} {θ θ' : H.root}
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (hθ' : ∀ β : H.root, b.height β ≤ b.height θ') :
    θ = θ' ∧ extendedSimpleRoot b θ hθ = extendedSimpleRoot b θ' hθ' ∧
      ∀ (β : H.root) γ, IsKilling.rootCoef b β γ ≤ IsKilling.rootCoef b θ γ := by
  obtain rfl : θ = θ' := IsKilling.eq_of_forall_height_le hθ hθ'
  exact ⟨rfl, rfl, IsKilling.rootCoef_le_highest hθ⟩

/-- Every base of a simple Lie algebra has a highest root, and only one, so the extended labels
are defined for every base. -/
theorem existsUnique_highest {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base) :
    ∃! θ : H.root, ∀ β : H.root, b.height β ≤ b.height θ :=
  IsKilling.existsUnique_forall_height_le b

/-- Non-example. The negative root is not a highest root, so it gives no labels. -/
theorem not_highest_neg : ∃ n : (cartan ℂ).root,
    (IsKilling.rootSystem (cartan ℂ)).root n = -root₂ ∧
      ¬∀ β : (cartan ℂ).root, base₂.height β ≤ base₂.height n := by
  obtain ⟨n, hn⟩ := exists_root_apply_neg_two ℂ
  have hr : (IsKilling.rootSystem (cartan ℂ)).root n = -root₂ :=
    form_ext (hn.trans (by rw [LinearMap.neg_apply, root₂_hCartan]))
  refine ⟨n, hr, fun h => ?_⟩
  have h1 := h top₂
  rcases root_cases n with ⟨-, hr', -⟩ | ⟨-, hh⟩
  · have h2 := LinearMap.congr_fun (hr'.symm.trans hr) (hCartan ℂ)
    rw [LinearMap.neg_apply, root₂_hCartan] at h2
    norm_num at h2
  · rw [height_top, hh] at h1
    norm_num at h1

open Classical in
/-- There are two roots. -/
theorem exists_univ : ∃ n : (cartan ℂ).root, top₂ ≠ n ∧
    (IsKilling.rootSystem (cartan ℂ)).root n = -root₂ ∧
    (Finset.univ : Finset (cartan ℂ).root) = {top₂, n} := by
  obtain ⟨n, hn⟩ := exists_root_apply_neg_two ℂ
  have hr : (IsKilling.rootSystem (cartan ℂ)).root n = -root₂ :=
    form_ext (hn.trans (by rw [LinearMap.neg_apply, root₂_hCartan]))
  refine ⟨n, fun e => ?_, hr, Finset.ext fun β => ?_⟩
  · have h := LinearMap.congr_fun hr (hCartan ℂ)
    rw [← e, LinearMap.neg_apply, root₂_hCartan] at h
    norm_num at h
  · simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases root_cases β with ⟨h, -, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr ((IsKilling.rootSystem (cartan ℂ)).root.injective (h.trans hr.symm))

/-! ## Vectors -/

/-- The vectors `e` and `f` of the two roots. -/
def rootVector (φ : Dual ℂ (cartan ℂ)) : g₂ :=
  if φ (hCartan ℂ) = 2 then e ℂ else if φ (hCartan ℂ) = -2 then f ℂ else 0

/-- The values of the root vectors. -/
theorem rootVector_values : rootVector root₂ = e ℂ ∧ rootVector (-root₂) = f ℂ := by
  constructor
  · rw [rootVector, if_pos root₂_hCartan]
  · rw [rootVector, LinearMap.neg_apply, root₂_hCartan, if_neg (by norm_num), if_pos rfl]

/-- The trace form pairs `f` and `e` to one. -/
theorem traceForm_f_e : traceForm ℂ (f ℂ) (e ℂ) = 1 := by
  rw [traceForm_apply]
  simp [e, f, val_single]

/-- The trace form pairs `e` and `f` to one. -/
theorem traceForm_e_f : traceForm ℂ (e ℂ) (f ℂ) = 1 := by
  rw [traceForm_apply]
  simp [e, f, val_single]

/-- The vectors lie in the root spaces of their roots. -/
theorem mem_rootSpace₂ :
    e ℂ ∈ rootSpace (cartan ℂ) root₂ ∧ f ℂ ∈ rootSpace (cartan ℂ) ⇑(-root₂) := by
  have h : ∀ x, root₂ x = 2 * x.1.val 0 0 := fun x => by
    conv_lhs => rw [eq_smul_hCartan ℂ x]
    rw [map_smul, root₂_hCartan, smul_eq_mul, mul_comm]
  exact ⟨e_mem_rootSpace ℂ h,
    f_mem_rootSpace ℂ fun x => by rw [LinearMap.neg_apply, h]⟩

/-- The vectors of the two roots are normalised. -/
theorem rootVector_normalised : IsNormalisedRootVectors (traceForm ℂ) (cartan ℂ) rootVector := by
  intro β
  rcases root_cases β with ⟨-, h, -⟩ | ⟨h, -⟩ <;> rewrite [h]
  · rewrite [rootVector_values.1, rootVector_values.2]
    exact ⟨mem_rootSpace₂.1, traceForm_e_f⟩
  · rewrite [neg_neg, rootVector_values.1, rootVector_values.2]
    exact ⟨mem_rootSpace₂.2, traceForm_f_e⟩

/-! ## The graded Casimir tensors -/

/-- The tensor of `h` with itself. -/
abbrev hh : g₂ ⊗[ℂ] g₂ := h ℂ ⊗ₜ[ℂ] h ℂ

/-- The Casimir tensor of the Cartan subalgebra is `h ⊗ h / 2`. -/
theorem cartanCasimir_value :
    cartanCasimir (traceForm ℂ) (cartan ℂ) = (2⁻¹ : ℂ) • (hCartan ℂ ⊗ₜ[ℂ] hCartan ℂ) := by
  let R := (traceForm ℂ).compl₁₂ ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂)
    ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂)
  have hv : ∀ x y : cartan ℂ, R x y = 2 * x.1.val 0 0 * y.1.val 0 0 := fun x y => by
    change traceForm ℂ x.1 y.1 = _
    rw [traceForm_apply, ((mem_cartan_iff ℂ _).1 x.2).1, ((mem_cartan_iff ℂ _).1 x.2).2]
    ring
  have hR : Function.Bijective R := by
    refine ⟨fun x y e => ?_, fun φ => ⟨(φ (hCartan ℂ) / 2) • hCartan ℂ, ?_⟩⟩
    · have h := LinearMap.congr_fun e (hCartan ℂ)
      rw [hv, hv, hCartan_val, mul_one, mul_one] at h
      rw [eq_smul_hCartan ℂ x, eq_smul_hCartan ℂ y, mul_left_cancel₀ two_ne_zero h]
    · refine form_ext ?_
      rw [map_smul, LinearMap.smul_apply, hv, hCartan_val, smul_eq_mul]
      ring
  change casimirTensor R = _
  rw [casimirTensor, dif_pos hR]
  have hid : (dualTensorHomEquiv ℂ (cartan ℂ) (cartan ℂ)).symm LinearMap.id =
      ((2⁻¹ : ℂ) • R (hCartan ℂ)) ⊗ₜ[ℂ] hCartan ℂ := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun x => ?_
    change x = ((2⁻¹ : ℂ) • R (hCartan ℂ)) x • hCartan ℂ
    rw [LinearMap.smul_apply, hv, hCartan_val, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      mul_one, inv_mul_cancel₀ (two_ne_zero' ℂ), one_mul]
    exact eq_smul_hCartan ℂ x
  rw [hid, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, map_smul, ← TensorProduct.smul_tmul',
    show (LinearEquiv.ofBijective R hR).symm (R (hCartan ℂ)) = hCartan ℂ from
      (LinearEquiv.ofBijective R hR).symm_apply_apply _]

/-- The Cartan component as a tensor of `sl₂`. -/
theorem map_cartanCasimir :
    TensorProduct.map ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂)
      ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂) (cartanCasimir (traceForm ℂ) (cartan ℂ)) =
      (2⁻¹ : ℂ) • hh := by
  rw [cartanCasimir_value, map_smul]
  rfl

open Classical in
/-- The graded tensors for the Coxeter number two, and for the modulus three, which shows the
orientation of the grading. -/
theorem coxeterCasimir_values :
    coxeterCasimir (traceForm ℂ) base₂ rootVector 2 0 = (2⁻¹ : ℂ) • hh ∧
      coxeterCasimir (traceForm ℂ) base₂ rootVector 2 1 =
        e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ ∧
      coxeterCasimir (traceForm ℂ) base₂ rootVector 3 1 = e ℂ ⊗ₜ[ℂ] f ℂ ∧
      coxeterCasimir (traceForm ℂ) base₂ rootVector 3 2 = f ℂ ⊗ₜ[ℂ] e ℂ := by
  obtain ⟨n, hn, hr, hu⟩ := exists_univ
  have h1 : base₂.height n = -1 := by
    rcases root_cases n with ⟨e, -, -⟩ | ⟨-, h⟩
    · exact absurd e.symm hn
    · exact h
  simp only [coxeterCasimir, hu, Finset.sum_pair hn, hr, neg_neg, rootVector_values, height_top,
    h1, map_cartanCasimir]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp +decide

/-! ## The triple and its isomorphism -/

/-- The labels have the same length. -/
theorem dualForm_labels :
    (cartan ℂ).dualForm (traceForm ℂ) (labels none) (labels none) =
      (cartan ℂ).dualForm (traceForm ℂ) (labels (some s₀)) (labels (some s₀)) := by
  rw [labels_values.2.1, labels_values.1, map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- The triple sending one label to another of the same length. -/
def singleTriple {V ι : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    {φ : ι → V} (a b : ι) (hne : b ≠ a) (h : B (φ b) (φ b) = B (φ a) (φ a)) :
    BelavinDrinfeldTriple B φ where
  source := {a}
  target := {b}
  map :=
    { toFun := fun _ => ⟨b, Finset.mem_singleton_self _⟩
      invFun := fun _ => ⟨a, Finset.mem_singleton_self _⟩
      left_inv := fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm
      right_inv := fun x => Subtype.ext (Finset.mem_singleton.1 x.2).symm }
  form_map := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain rfl := Finset.mem_singleton.1 hx
    obtain rfl := Finset.mem_singleton.1 hy
    exact h
  nilpotent γ := ⟨0, fun _ => γ, rfl, fun j => j.elim0, by simpa using hne⟩

/-- The triple `α ↦ -α`. -/
def triple : BelavinDrinfeldTriple ((cartan ℂ).dualForm (traceForm ℂ)) labels :=
  singleTriple (some s₀) none (Option.some_ne_none s₀).symm dualForm_labels

/-- The triple without labels. -/
noncomputable def emptyTriple : BelavinDrinfeldTriple ((cartan ℂ).dualForm (traceForm ℂ)) labels where
  source := ∅
  target := ∅
  map := Equiv.refl _
  form_map γ := absurd γ.2 (Finset.notMem_empty _)
  nilpotent γ := absurd γ.2 (Finset.notMem_empty _)

/-- The label of the first set. -/
def theLabel : triple.source := ⟨some s₀, Finset.mem_singleton_self _⟩

/-- The root of the label of the first set. -/
theorem theLabel_root :
    extendedSimpleRoot base₂ top₂ top₂_highest (theLabel : Option base₂.support) = root₂ := labels_values.1

/-- The value of the label of the first set at `h`. -/
theorem theLabel_hCartan : labels (theLabel : Option base₂.support) (hCartan ℂ) = 2 :=
  labels_values.2.2.1

/-- The only label of the first set. -/
theorem source_eq (γ : triple.source) : γ = theLabel :=
  Subtype.ext (Finset.mem_singleton.1 γ.2)

/-- A sum over the first set has one term. -/
theorem sum_source {M : Type*} [AddCommMonoid M] (F : triple.source → M) :
    ∑ γ, F γ = F theLabel :=
  (Finset.sum_eq_single _ (fun γ _ h => absurd (source_eq γ) h)
    fun h => absurd (Finset.mem_univ _) h)

/-- The first set spans only `α` among the roots. -/
theorem isSourceRoot_iff (x : Dual ℂ (cartan ℂ)) : IsSourceRoot top₂_highest triple.source x ↔ x = root₂ := by
  constructor
  · rintro ⟨⟨β, rfl⟩, c, hc⟩
    rw [sum_source] at hc
    rcases root_cases β with ⟨-, h, -⟩ | ⟨h, -⟩
    · exact h
    · have h2 := LinearMap.congr_fun (h.symm.trans hc) (hCartan ℂ)
      rw [LinearMap.neg_apply, LinearMap.smul_apply, nsmul_eq_mul, theLabel_hCartan,
        root₂_hCartan] at h2
      have h3 : ((c theLabel + 1 : ℕ) : ℂ) = 0 := by
        push_cast
        linear_combination -h2 / 2
      exact absurd h3 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  · rintro rfl
    exact ⟨⟨top₂, rfl⟩, fun _ => 1, by rw [sum_source, one_nsmul]; rfl⟩

/-- No root lies in the span of no label. -/
theorem not_isSourceRoot_empty (x : Dual ℂ (cartan ℂ)) : ¬IsSourceRoot top₂_highest emptyTriple.source x := by
  rintro ⟨⟨β, rfl⟩, c, hc⟩
  exact (IsKilling.rootSystem (cartan ℂ)).ne_zero β
    (hc.trans (Finset.sum_eq_zero fun γ _ => absurd γ.2 (Finset.notMem_empty _)))

/-- The vectors `E` of the labels. -/
def labelE (o : Option base₂.support) : g₂ := o.elim (f ℂ) fun _ => e ℂ

/-- The vectors `F` of the labels. -/
def labelF (o : Option base₂.support) : g₂ := o.elim (e ℂ) fun _ => f ℂ

/-- The vectors of the labels lie in their root spaces and pair to one. -/
theorem labels_vectors (o : Option base₂.support) :
    labelE o ∈ rootSpace (cartan ℂ) (labels o) ∧
      labelF o ∈ rootSpace (cartan ℂ) ⇑(-labels o) ∧ traceForm ℂ (labelE o) (labelF o) = 1 := by
  cases o with
  | none =>
    refine ⟨mem_rootSpace₂.2, ?_, traceForm_f_e⟩
    rw [labels_values.2.1, neg_neg]
    exact mem_rootSpace₂.1
  | some s =>
    obtain rfl := label_eq s
    exact ⟨mem_rootSpace₂.1, mem_rootSpace₂.2, traceForm_e_f⟩

/-- A set with one label generates the whole algebra. -/
theorem rootSubalgebra_top (o : Option base₂.support) : rootSubalgebra labels {o} = ⊤ := by
  have he : ∀ x ∈ ({labelE o, labelF o} : Set g₂), x ∈ rootSubalgebra labels {o} := by
    intro x hx
    refine LieSubalgebra.subset_lieSpan
      (Set.mem_iUnion₂.2 ⟨o, Finset.mem_singleton_self _, ?_⟩)
    rcases hx with rfl | rfl
    · exact Or.inl (labels_vectors o).1
    · exact Or.inr (labels_vectors o).2.1
  cases o with
  | none => exact eq_top_of_mem ℂ (he _ (Or.inr rfl)) (he _ (Or.inl rfl))
  | some s => exact eq_top_of_mem ℂ (he _ (Or.inl rfl)) (he _ (Or.inr rfl))

/-- Conjugation by the permutation of the two coordinates. -/
def swap : g₂ ≃ₗ⁅ℂ⁆ g₂ where
  toFun x := ⟨x.1.submatrix Fin.rev Fin.rev, by
    change Matrix.trace (x.1.submatrix Fin.rev Fin.rev) = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.submatrix_apply] at h ⊢
    rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl, add_comm]
    exact h⟩
  invFun x := ⟨x.1.submatrix Fin.rev Fin.rev, by
    change Matrix.trace (x.1.submatrix Fin.rev Fin.rev) = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.submatrix_apply] at h ⊢
    rw [show Fin.rev (0 : Fin 2) = 1 from rfl, show Fin.rev (1 : Fin 2) = 0 from rfl, add_comm]
    exact h⟩
  left_inv x := Subtype.ext <| by ext a b; simp
  right_inv x := Subtype.ext <| by ext a b; simp
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  map_lie' {x y} := Subtype.ext <| by
    change (x.1 * y.1 - y.1 * x.1).submatrix Fin.revPerm Fin.revPerm =
      x.1.submatrix Fin.revPerm Fin.revPerm * y.1.submatrix Fin.revPerm Fin.revPerm -
        y.1.submatrix Fin.revPerm Fin.revPerm * x.1.submatrix Fin.revPerm Fin.revPerm
    rw [Matrix.submatrix_sub, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rfl

/-- The exchange of `e` and `f`. -/
theorem swap_values : swap (e ℂ) = f ℂ ∧ swap (f ℂ) = e ℂ := by
  constructor <;> refine Subtype.ext ?_ <;> ext a b <;> fin_cases a <;> fin_cases b <;> rfl

/-- The isomorphism of the triple. -/
def isom : rootSubalgebra labels triple.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels triple.target :=
  LieEquiv.ofSubalgebras _ _ swap (by
    change (rootSubalgebra labels {some s₀}).map swap.toLieHom = rootSubalgebra labels {none}
    rw [rootSubalgebra_top, rootSubalgebra_top]
    refine SetLike.ext fun x => iff_of_true ?_ trivial
    exact ⟨swap.symm x, trivial, swap.apply_symm_apply x⟩)

/-- An automorphism of the whole algebra restricts to the isomorphism of a triple when it moves
the vectors along the triple. -/
theorem isTripleIsomorphism_ofSubalgebras {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {B : LinearMap.BilinForm ℂ g} {b : (IsKilling.rootSystem H).Base} {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)}
    {E F : Option b.support → g} (φ : g ≃ₗ⁅ℂ⁆ g)
    (hmap : (rootSubalgebra (extendedSimpleRoot b θ hθ) T.source).map φ.toLieHom =
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target)
    (hmem : ∀ x, x ∈ rootSubalgebra (extendedSimpleRoot b θ hθ) T.source)
    (hB : B.Nondegenerate) (hBi : B.lieInvariant g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    (hval : ∀ γ : T.source, φ (E γ) = E (T.map γ) ∧ φ (F γ) = F (T.map γ)) :
    IsTripleIsomorphism T E F (LieEquiv.ofSubalgebras _ _ φ hmap) :=
  ⟨hB, hBi, hEF, fun γ => ⟨⟨hmem _, (hval γ).1⟩, ⟨hmem _, (hval γ).2⟩⟩⟩

/-- The bracket of the two vectors of a label is the vector of the Cartan subalgebra that the form
pairs with any other as the root of the label does. -/
theorem isTripleIsomorphism_lie_vectors {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {B : LinearMap.BilinForm ℂ g} {b : (IsKilling.rootSystem H).Base} {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)}
    {E F : Option b.support → g}
    {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
    (h : IsTripleIsomorphism T E F ϑ) (o : Option b.support) :
    ⁅E o, F o⁆ ∈ H ∧ ∀ x : H, B ⁅E o, F o⁆ x = extendedSimpleRoot b θ hθ o x := by
  obtain ⟨-, hB, h, -⟩ := h
  obtain ⟨hE, hF, h⟩ := h o
  refine ⟨?_, fun x => ?_⟩
  · have := lie_mem_genWeightSpace_of_mem_genWeightSpace hE hF
    rw [add_neg_cancel] at this
    simpa using this
  · have h1 : ⁅(x : g), F o⁆ = -extendedSimpleRoot b θ hθ o x • F o :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hF x
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hB, neg_neg, ← lie_skew, h1]
    simp [h]

/-- The first subalgebra is everything. -/
theorem mem_source (x : g₂) : x ∈ rootSubalgebra labels triple.source := by
  change x ∈ rootSubalgebra labels {some s₀}
  rw [rootSubalgebra_top]
  trivial

/-- The isomorphism exchanging `e` and `f` is attached to the triple. -/
theorem isom_isTripleIsomorphism : IsTripleIsomorphism triple labelE labelF isom :=
  isTripleIsomorphism_ofSubalgebras swap _ mem_source (nondegenerate_traceForm ℂ)
    (lieInvariant_traceForm ℂ) labels_vectors fun γ => by
    rewrite [source_eq γ]
    exact swap_values

/-- Other normalised vectors for the label `-α` are not matched by this isomorphism. -/
theorem not_isTripleIsomorphism :
    (∀ o, (o.elim ((2 : ℂ) • f ℂ) fun _ => e ℂ : g₂) ∈ rootSpace (cartan ℂ) (labels o) ∧
        (o.elim ((2⁻¹ : ℂ) • e ℂ) fun _ => f ℂ : g₂) ∈ rootSpace (cartan ℂ) ⇑(-labels o) ∧
        traceForm ℂ (o.elim ((2 : ℂ) • f ℂ) fun _ => e ℂ)
          (o.elim ((2⁻¹ : ℂ) • e ℂ) fun _ => f ℂ) = 1) ∧
      ¬IsTripleIsomorphism triple (fun o => o.elim ((2 : ℂ) • f ℂ) fun _ => e ℂ)
        (fun o => o.elim ((2⁻¹ : ℂ) • e ℂ) fun _ => f ℂ) isom := by
  refine ⟨fun o => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := labels_vectors o
    cases o with
    | none =>
      refine ⟨Submodule.smul_mem _ _ h1, Submodule.smul_mem _ _ h2, ?_⟩
      change traceForm ℂ ((2 : ℂ) • f ℂ) ((2⁻¹ : ℂ) • e ℂ) = 1
      rw [map_smul, map_smul, LinearMap.smul_apply, traceForm_f_e]
      norm_num
    | some s => exact ⟨h1, h2, h3⟩
  · obtain ⟨⟨_, h1⟩, -⟩ := h.2.2.2 theLabel
    change swap (e ℂ) = (2 : ℂ) • f ℂ at h1
    rw [swap_values.1] at h1
    have := congrArg (fun x : g₂ => x.1 1 0) h1
    norm_num [f, val_single] at this

/-- The automorphism `x ↦ Q x Q⁻¹` for `Q = !![0, 1; 1, 1]`: it sends `e` to `f`, and `f` to
`e - h - f`. -/
def twist : g₂ ≃ₗ⁅ℂ⁆ g₂ where
  toFun x := ⟨!![-x.1 0 0 - x.1 1 0, x.1 1 0; x.1 0 1 - 2 * x.1 0 0 - x.1 1 0,
    x.1 0 0 + x.1 1 0], by
    change Matrix.trace !![-x.1 0 0 - x.1 1 0, x.1 1 0; x.1 0 1 - 2 * x.1 0 0 - x.1 1 0,
      x.1 0 0 + x.1 1 0] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩
  invFun x := ⟨!![-x.1 0 0 - x.1 0 1, x.1 1 0 - 2 * x.1 0 0 - x.1 0 1; x.1 0 1,
    x.1 0 0 + x.1 0 1], by
    change Matrix.trace !![-x.1 0 0 - x.1 0 1, x.1 1 0 - 2 * x.1 0 0 - x.1 0 1; x.1 0 1,
      x.1 0 0 + x.1 0 1] = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩
  left_inv x := Subtype.ext <| by
    have h1 : x.1 1 1 = -x.1 0 0 := val_one_one ℂ x
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1] <;> ring
  right_inv x := Subtype.ext <| by
    have h1 : x.1 1 1 = -x.1 0 0 := val_one_one ℂ x
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1] <;> ring
  map_add' x y := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_lie' {x y} := Subtype.ext <| by
    change _ = (!![-x.1 0 0 - x.1 1 0, x.1 1 0; x.1 0 1 - 2 * x.1 0 0 - x.1 1 0,
        x.1 0 0 + x.1 1 0] * !![-y.1 0 0 - y.1 1 0, y.1 1 0;
        y.1 0 1 - 2 * y.1 0 0 - y.1 1 0, y.1 0 0 + y.1 1 0] -
      !![-y.1 0 0 - y.1 1 0, y.1 1 0; y.1 0 1 - 2 * y.1 0 0 - y.1 1 0, y.1 0 0 + y.1 1 0] *
        !![-x.1 0 0 - x.1 1 0, x.1 1 0; x.1 0 1 - 2 * x.1 0 0 - x.1 1 0,
          x.1 0 0 + x.1 1 0] : Matrix (Fin 2) (Fin 2) ℂ)
    have hx : x.1 1 1 = -x.1 0 0 := val_one_one ℂ x
    have hy : y.1 1 1 = -y.1 0 0 := val_one_one ℂ y
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
        <;> ring

/-- The entries of an image under `twist`. -/
theorem twist_val (x : g₂) : (twist x).1 = !![-x.1 0 0 - x.1 1 0, x.1 1 0;
    x.1 0 1 - 2 * x.1 0 0 - x.1 1 0, x.1 0 0 + x.1 1 0] :=
  rfl

/-- The restriction of `twist` to the subalgebras of the triple. -/
def twistIsom : rootSubalgebra labels triple.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels triple.target :=
  LieEquiv.ofSubalgebras _ _ twist (by
    change (rootSubalgebra labels {some s₀}).map twist.toLieHom = rootSubalgebra labels {none}
    rw [rootSubalgebra_top, rootSubalgebra_top]
    refine SetLike.ext fun x => iff_of_true ?_ trivial
    exact ⟨twist.symm x, trivial, twist.apply_symm_apply x⟩)

/-- The images of `E` alone do not fix the isomorphism: `twist` sends `E γ` to `E (T γ)` and is
not attached to the triple, as it moves `F γ` elsewhere. -/
theorem not_isTripleIsomorphism_twist :
    twist (e ℂ) = f ℂ ∧ ¬IsTripleIsomorphism triple labelE labelF twistIsom := by
  refine ⟨?_, fun h => ?_⟩
  · refine Subtype.ext ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twist_val, e, f, val_single]
  · obtain ⟨-, ⟨_, h1⟩⟩ := h.2.2.2 theLabel
    change twist (f ℂ) = e ℂ at h1
    have := congrArg (fun x : g₂ => x.1 0 0) h1
    simp [twist_val, e, f, val_single] at this

/-- Vectors that are not generators of the labels are not admitted, whatever the isomorphism:
zero vectors, and vectors of the opposite root spaces. -/
theorem not_isTripleIsomorphism_generators
    (ϑ : rootSubalgebra labels triple.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels triple.target) :
    ¬IsTripleIsomorphism triple 0 0 ϑ ∧ ¬IsTripleIsomorphism triple labelF labelE ϑ := by
  constructor <;> rintro ⟨-, -, h, -⟩
  · have h1 := (h none).2.2
    simp at h1
  · have h1 := (h (some s₀)).1
    have h2 : f ℂ ∈ rootSpace (cartan ℂ) ⇑(-root₂) := mem_rootSpace₂.2
    have h3 : f ℂ ∈ rootSpace (cartan ℂ) ⇑root₂ := h1
    have hne : (⇑root₂ : cartan ℂ → ℂ) ≠ ⇑(-root₂) := fun e => by
      have := congrFun e (hCartan ℂ)
      rw [LinearMap.neg_apply, root₂_hCartan] at this
      norm_num at this
    have := (iSupIndep_genWeightSpace ℂ (cartan ℂ) g₂).pairwiseDisjoint hne
    have h0 : f ℂ = 0 := (LieSubmodule.mem_bot _).1 (this.le_bot ⟨h3, h2⟩)
    have := congrArg (fun x : g₂ => x.1 1 0) h0
    norm_num [f, val_single] at this

/-- The zero form admits no triple isomorphism. -/
theorem not_isTripleIsomorphism_zero_form
    (T : BelavinDrinfeldTriple ((cartan ℂ).dualForm (0 : LinearMap.BilinForm ℂ g₂)) labels)
    (E F : Option base₂.support → g₂)
    (ϑ : rootSubalgebra labels T.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels T.target) :
    ¬IsTripleIsomorphism T E F ϑ := by
  rintro ⟨-, -, h, -⟩
  have h1 := (h none).2.2
  simp at h1

/-- The upper right entry of a matrix. -/
def corner : g₂ →ₗ[ℂ] ℂ := Matrix.entryLinearMap ℂ ℂ 0 1 ∘ₗ g₂.incl.toLinearMap

/-- The form must be invariant.  The trace form plus the product of the upper right entries is
symmetric and nondegenerate, it agrees with the trace form on the Cartan subalgebra, and the
vectors of the labels pair to one; but it admits no triple isomorphism. -/
theorem not_isTripleIsomorphism_not_invariant
    (T : BelavinDrinfeldTriple
      ((cartan ℂ).dualForm (traceForm ℂ + corner.smulRight corner)) labels)
    (ϑ : rootSubalgebra labels T.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels T.target) :
    ¬IsTripleIsomorphism T labelE labelF ϑ := by
  rintro ⟨-, h, -⟩
  have h1 := h (hCartan ℂ : g₂) (e ℂ) (e ℂ)
  have h2 : ⁅(hCartan ℂ : g₂), e ℂ⁆ = (2 : ℂ) • e ℂ := by
    rw [← root₂_hCartan]
    exact IsKilling.lie_eq_smul_of_mem_rootSpace mem_rootSpace₂.1 (hCartan ℂ)
  have h3 : traceForm ℂ (e ℂ) (e ℂ) = 0 := by simp [traceForm_apply, e, val_single]
  have h4 : corner (e ℂ) = 1 := by simp [corner, e, val_single]
  rw [h2] at h1
  simp [h3, h4] at h1
  norm_num at h1

/-- The vectors of all labels are generators, not only those of the first set: `twist` moves `e`
to `f` and `f` to a vector that is no root vector, so it is not attached to the triple for this
vector either. -/
theorem not_isTripleIsomorphism_target :
    ¬IsTripleIsomorphism triple labelE (fun o => o.elim (twist (f ℂ)) fun _ => f ℂ)
      twistIsom := by
  rintro ⟨-, -, h, -⟩
  have h1 : ⁅Sl2Chevalley.h ℂ, twist (f ℂ)⁆ = (-labels none) (hCartan ℂ) • twist (f ℂ) :=
    IsKilling.lie_eq_smul_of_mem_rootSpace (h none).2.1 (hCartan ℂ)
  have h2 := congrArg (fun x : g₂ => x.1 0 0) h1
  simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Sl2Chevalley.h, f, val_single,
    val_singleSubSingle, twist_val, labels_values.2.2.2, Matrix.vecMul, dotProduct] at h2

/-- The entries of an image under the inverse of `twist`. -/
theorem twist_symm_val (x : g₂) : (twist.symm x).1 = !![-x.1 0 0 - x.1 0 1,
    x.1 1 0 - 2 * x.1 0 0 - x.1 0 1; x.1 0 1, x.1 0 0 + x.1 0 1] :=
  rfl

/-- The restriction of the inverse of `twist` to the subalgebras of the triple. -/
def twistSymmIsom : rootSubalgebra labels triple.source ≃ₗ⁅ℂ⁆ rootSubalgebra labels triple.target :=
  LieEquiv.ofSubalgebras _ _ twist.symm (by
    change (rootSubalgebra labels {some s₀}).map twist.symm.toLieHom = rootSubalgebra labels {none}
    rw [rootSubalgebra_top, rootSubalgebra_top]
    refine SetLike.ext fun x => iff_of_true ?_ trivial
    exact ⟨twist x, trivial, twist.symm_apply_apply x⟩)

/-- The same holds for the vectors `E`: the inverse of `twist` moves `f` to `e` and `e` to a vector
that is no root vector, so it is not attached to the triple for this vector. -/
theorem not_isTripleIsomorphism_target_left :
    ¬IsTripleIsomorphism triple (fun o => o.elim (twist.symm (e ℂ)) fun _ => e ℂ) labelF
      twistSymmIsom := by
  rintro ⟨-, -, h, -⟩
  have h1 : ⁅Sl2Chevalley.h ℂ, twist.symm (e ℂ)⁆ =
      (labels none) (hCartan ℂ) • twist.symm (e ℂ) :=
    IsKilling.lie_eq_smul_of_mem_rootSpace (h none).1 (hCartan ℂ)
  have h2 := congrArg (fun x : g₂ => x.1 0 0) h1
  simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Sl2Chevalley.h, e, val_single,
    val_singleSubSingle, twist_symm_val, labels_values.2.2.2, Matrix.vecMul, dotProduct] at h2

/-- An invariant form that is not zero is nondegenerate, so that the first condition on the
isomorphism of a triple follows from the others. -/
theorem nondegenerate_of_lieInvariant {g : Type} [LieRing g] [LieAlgebra ℂ g] [IsSimple ℂ g]
    {B : LinearMap.BilinForm ℂ g} (hB : B.lieInvariant g) {x y : g} (h : B x y ≠ 0) :
    B.Nondegenerate := by
  have key : ∀ Φ : LinearMap.BilinForm ℂ g, Φ.lieInvariant g → ∀ x y : g, Φ x y ≠ 0 →
      Φ.SeparatingRight := by
    intro Φ hΦ x y h z hz
    have hbot := (IsSimple.eq_bot_or_eq_top (R := ℂ)
      (InvariantForm.orthogonal Φ hΦ ⊤)).resolve_right fun ht => h <| by
        have hy : y ∈ InvariantForm.orthogonal Φ hΦ ⊤ := by
          rw [ht]
          exact LieSubmodule.mem_top y
        exact (InvariantForm.mem_orthogonal Φ hΦ _ _).1 hy x (LieSubmodule.mem_top x)
    have hz' : z ∈ InvariantForm.orthogonal Φ hΦ ⊤ :=
      (InvariantForm.mem_orthogonal Φ hΦ _ _).2 fun x _ => hz x
    rw [hbot] at hz'
    exact (LieSubmodule.mem_bot z).1 hz'
  refine ⟨fun z hz => key B.flip (fun a b c => ?_) y x h z hz, key B hB x y h⟩
  change B c ⁅a, b⁆ = -B ⁅a, c⁆ b
  rw [hB, neg_neg]

/-- The iterates of the isomorphism, and the value `0` outside the domain. -/
theorem iterateOn_values :
    iterateOn isom 1 (e ℂ) = f ℂ ∧ iterateOn isom 2 (e ℂ) = e ℂ ∧
      iterateOn (LieEquiv.refl (R := ℂ) (L₁ := (⊥ : LieSubalgebra ℂ g₂))) 1 (e ℂ) = 0 := by
  have step : ∀ x, iterateOn isom 1 x = swap x := fun x => by
    simp only [iterateOn, Function.iterate_one]
    rw [dif_pos (mem_source x)]
    rfl
  refine ⟨(step _).trans swap_values.1, ?_, ?_⟩
  · have : iterateOn isom 2 (e ℂ) = iterateOn isom 1 (iterateOn isom 1 (e ℂ)) := rfl
    rw [this, step, step, swap_values.1, swap_values.2]
  · simp only [iterateOn, Function.iterate_one]
    refine dif_neg fun he => ?_
    have := congrArg (fun x : g₂ => x.1 0 1) ((LieSubalgebra.mem_bot _).1 he)
    norm_num [e, val_single] at this

/-! ## The r-matrix -/

/-- The Cartan part `h ⊗ h / 4`. -/
abbrev cartanPart : cartan ℂ ⊗[ℂ] cartan ℂ := (4⁻¹ : ℂ) • (hCartan ℂ ⊗ₜ[ℂ] hCartan ℂ)

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The Cartan part is compatible with the triple. -/
theorem cartanPart_compatible : IsCompatibleCartanPart triple cartanPart := by
  refine ⟨?_, fun γ => ?_⟩
  · rw [cartanCasimir_value, map_smul, TensorProduct.comm_tmul, ← add_smul]
    norm_num
  · obtain rfl := source_eq γ
    change TensorProduct.lid ℂ (cartan ℂ) ((labels none).rTensor (cartan ℂ) cartanPart) +
      TensorProduct.rid ℂ (cartan ℂ) ((labels (some s₀)).lTensor (cartan ℂ) cartanPart) = 0
    simp only [cartanPart, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.lid_tmul, TensorProduct.rid_tmul, labels_values.2.2.1, labels_values.2.2.2]
    module

/-- The terms of the last sum, for a triple with one label whose only root of `Δ₁` is its label and
whose image is not that label. -/
theorem wedge_set_of_single {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {B : LinearMap.BilinForm ℂ g}
    {b : (IsKilling.rootSystem H).Base} {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (γ : T.source)
    (hγ : ∀ γ', γ' = γ)
    (hsr : ∀ x, IsSourceRoot hθ T.source x ↔ x = extendedSimpleRoot b θ hθ γ)
    (hn : ∀ n : ℕ, n • extendedSimpleRoot b θ hθ γ = extendedSimpleRoot b θ hθ γ → n = 1)
    (hd : ∀ d : ℤ, d • extendedSimpleRoot b θ hθ γ = extendedSimpleRoot b θ hθ γ →
      d • extendedSimpleRoot b θ hθ (T.map γ) ≠ extendedSimpleRoot b θ hθ γ) :
    {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ (∃ β : H.root,
        ∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ = (IsKilling.rootSystem H).root β) ∧
        ∀ i < p.1, ∃ x, T.MapsPow i (∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ) x ∧
          IsSourceRoot hθ T.source x} =
      {(1, fun _ => 1)} := by
  have hsum : ∀ {M : Type _} [AddCommMonoid M] (G : T.source → M), ∑ δ, G δ = G γ :=
    fun G => Finset.sum_eq_single γ (fun δ _ h => absurd (hγ δ) h)
      fun h => absurd (Finset.mem_univ _) h
  ext ⟨k, c⟩
  constructor
  · rintro ⟨hk, -, hi⟩
    obtain ⟨x, (hx : _ = x), hx'⟩ := hi 0 hk
    rw [(hsr x).1 hx', hsum] at hx
    have hc : c = fun _ => 1 := funext fun δ => by rw [hγ δ]; exact hn _ hx
    subst hc
    refine Prod.ext ?_ rfl
    by_contra hne
    change ¬k = 1 at hne
    change 1 ≤ k at hk
    obtain ⟨y, ⟨z, (hz : _ = z), d, h1, h2⟩, hy⟩ := hi 1 (by change 1 < k; omega)
    rw [hsum, one_nsmul] at hz
    subst hz
    rw [hsum] at h1 h2
    rw [(hsr y).1 hy] at h2
    exact hd _ h1.symm h2.symm
  · intro hp
    obtain ⟨rfl, rfl⟩ : k = 1 ∧ c = fun _ => 1 := by simpa using hp
    obtain ⟨β, hβ⟩ := ((hsr _).2 rfl).1
    refine ⟨le_rfl, ⟨β, by rw [hsum, one_nsmul, hβ]⟩, fun i hi =>
      ⟨extendedSimpleRoot b θ hθ γ, ?_, (hsr _).2 rfl⟩⟩
    obtain rfl : i = 0 := by omega
    exact (hsum _).trans (one_nsmul _)

/-- The terms of the last sum: the first iterate of `α` alone. -/
theorem wedge_set :
    {p : ℕ × (triple.source → ℕ) | 1 ≤ p.1 ∧ (∃ β : (cartan ℂ).root,
        ∑ γ, p.2 γ • labels γ = (IsKilling.rootSystem (cartan ℂ)).root β) ∧
        ∀ i < p.1, ∃ x, triple.MapsPow i (∑ γ, p.2 γ • labels γ) x ∧ IsSourceRoot top₂_highest triple.source x} =
      {(1, fun _ => 1)} := by
  have hv : labels (some s₀) (hCartan ℂ) = 2 ∧ labels none (hCartan ℂ) = -2 :=
    labels_values.2.2
  refine wedge_set_of_single triple theLabel source_eq
    isSourceRoot_iff (fun n hn => ?_) fun d hd hd' => ?_
  · have h2 : (n • labels (some s₀)) (hCartan ℂ) = labels (some s₀) (hCartan ℂ) :=
      LinearMap.congr_fun hn _
    rw [LinearMap.smul_apply, nsmul_eq_mul, hv.1] at h2
    have h3 : (n : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h2 / 2
    exact Nat.cast_injective h3
  · have e1 : (d • labels (some s₀)) (hCartan ℂ) = labels (some s₀) (hCartan ℂ) :=
      LinearMap.congr_fun hd _
    have e2 : (d • labels none) (hCartan ℂ) = labels (some s₀) (hCartan ℂ) :=
      LinearMap.congr_fun hd' _
    rw [LinearMap.smul_apply, zsmul_eq_mul, hv.1] at e1 e2
    rw [hv.2] at e2
    have h4 : (4 : ℂ) = 0 := by linear_combination -e1 - e2
    norm_num at h4

/-- The r-matrix when the last sum has only the first iterate of one root of degree one. -/
theorem trigonometricRMatrix_of_single {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {B : LinearMap.BilinForm ℂ g} {b : (IsKilling.rootSystem H).Base} {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (γ : T.source)
    (hγ : ∀ γ', γ' = γ)
    (hset : {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ (∃ β : H.root,
        ∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ = (IsKilling.rootSystem H).root β) ∧
        ∀ i < p.1, ∃ x, T.MapsPow i (∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ) x ∧
          IsSourceRoot hθ T.source x} = {(1, fun _ => 1)})
    (v : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H)
    (n : ℕ) (hn : (b.height θ).toNat + 1 = n) (u : ℂ) :
    trigonometricRMatrix T v ϑ r₀ u =
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ +
        (Complex.exp u - 1)⁻¹ • ∑ j ∈ Finset.range n,
          Complex.exp (j * u / n) • coxeterCasimir B b v n (j : ZMod n) +
        (Complex.exp (-(u / n)) •
            (v (-extendedSimpleRoot b θ hθ γ) ⊗ₜ[ℂ] iterateOn ϑ 1 (v (extendedSimpleRoot b θ hθ γ))) -
          Complex.exp (u / n) •
            (iterateOn ϑ 1 (v (extendedSimpleRoot b θ hθ γ)) ⊗ₜ[ℂ]
              v (-extendedSimpleRoot b θ hθ γ))) := by
  subst hn
  have hu : (Finset.univ : Finset T.source) = {γ} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun δ _ => hγ δ⟩
  unfold trigonometricRMatrix
  dsimp only
  rw [hset, finsum_mem_singleton]
  simp only [hu, Finset.sum_singleton, one_nsmul, Nat.cast_one, one_mul]

/-- The r-matrix when no root lies in `Δ₁`. -/
theorem trigonometricRMatrix_of_empty {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {B : LinearMap.BilinForm ℂ g} {b : (IsKilling.rootSystem H).Base} {θ : H.root}
    {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
    (hT : ∀ x, ¬IsSourceRoot hθ T.source x) (v : Dual ℂ H → g)
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H)
    (n : ℕ) (hn : (b.height θ).toNat + 1 = n) (u : ℂ) :
    trigonometricRMatrix T v ϑ r₀ u =
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ +
        (Complex.exp u - 1)⁻¹ • ∑ j ∈ Finset.range n,
          Complex.exp (j * u / n) • coxeterCasimir B b v n (j : ZMod n) := by
  subst hn
  have hs : {p : ℕ × (T.source → ℕ) | 1 ≤ p.1 ∧ (∃ β : H.root,
      ∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ = (IsKilling.rootSystem H).root β) ∧
      ∀ i < p.1, ∃ x, T.MapsPow i (∑ δ, p.2 δ • extendedSimpleRoot b θ hθ δ) x ∧
        IsSourceRoot hθ T.source x} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨x, -, hx⟩ := hp.2.2 0 hp.1
    exact hT x hx
  unfold trigonometricRMatrix
  dsimp only
  rw [hs, finsum_mem_empty, add_zero]

/-- The Coxeter number is two. -/
theorem coxeter_number : (base₂.height top₂).toNat + 1 = 2 := by
  rw [height_top]
  rfl

/-- The sum of the graded tensors. -/
theorem graded_sum (u : ℂ) :
    ∑ j ∈ Finset.range 2, Complex.exp (j * u / (2 : ℕ)) •
        coxeterCasimir (traceForm ℂ) base₂ rootVector 2 (j : ZMod 2) =
      (2⁻¹ : ℂ) • hh + Complex.exp (u / 2) • (e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ) := by
  rewrite [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_one, coxeterCasimir_values.1,
    coxeterCasimir_values.2.1, zero_mul, zero_div, Complex.exp_zero, one_smul, one_mul,
    Nat.cast_ofNat]
  rfl

/-- The Cartan part in `g ⊗ g`. -/
theorem map_cartanPart :
    TensorProduct.map ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂)
      ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] g₂) cartanPart = (4⁻¹ : ℂ) • hh := by
  rw [map_smul]
  rfl

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The r-matrix of the triple `α ↦ -α`. -/
theorem trigonometricRMatrix_value (u : ℂ) :
    trigonometricRMatrix triple rootVector isom cartanPart u =
      (4⁻¹ : ℂ) • hh +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • hh +
          Complex.exp (u / 2) • (e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ)) +
        (Complex.exp (-(u / 2)) - Complex.exp (u / 2)) • (f ℂ ⊗ₜ[ℂ] f ℂ) := by
  rewrite [trigonometricRMatrix_of_single triple theLabel source_eq
    wedge_set rootVector isom cartanPart 2 coxeter_number u, graded_sum, map_cartanPart,
    theLabel_root,
    rootVector_values.1, rootVector_values.2, iterateOn_values.1, sub_smul, Nat.cast_ofNat]
  rfl

/-- Without labels only the Cartan part and the graded Casimir tensors remain. -/
theorem trigonometricRMatrix_empty (ϑ : rootSubalgebra labels emptyTriple.source ≃ₗ⁅ℂ⁆
      rootSubalgebra labels emptyTriple.target) (u : ℂ) :
    trigonometricRMatrix emptyTriple rootVector ϑ cartanPart u =
      (4⁻¹ : ℂ) • hh +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • hh +
          Complex.exp (u / 2) • (e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ)) := by
  rewrite [trigonometricRMatrix_of_empty emptyTriple not_isSourceRoot_empty rootVector ϑ
    cartanPart 2 coxeter_number u, graded_sum, map_cartanPart]
  rfl

/-! ## Iterates and degrees in type `A₂` -/

section TwoSteps

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {B : LinearMap.BilinForm ℂ g}
  {bas : LieAlgebra.Basis (Fin 2) H} {θ : H.root}
  {hmax : ∀ β : H.root, bas.base.height β ≤ bas.base.height θ}
  (hθ : (IsKilling.rootSystem H).root θ = bas.baseSupp 0 + bas.baseSupp 1)
  (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot bas.base θ hmax))
  (γ₁ γ₀ : T.source) (h₁ : γ₁.1 = some (bas.baseSupportEquiv 1))
  (h₀ : γ₀.1 = some (bas.baseSupportEquiv 0)) (hγ : ∀ γ, γ = γ₁ ∨ γ = γ₀)
  (hm₁ : (T.map γ₁).1 = γ₀.1) (hm₀ : (T.map γ₀).1 = none)
include hθ h₁ h₀ hm₁ hm₀

/-- The vectors of the labels and of their images. -/
theorem chain_values :
    γ₁ ≠ γ₀ ∧ extendedSimpleRoot bas.base θ hmax γ₁.1 = bas.baseSupp 1 ∧
      extendedSimpleRoot bas.base θ hmax γ₀.1 = bas.baseSupp 0 ∧
      extendedSimpleRoot bas.base θ hmax (T.map γ₁).1 = bas.baseSupp 0 ∧
      extendedSimpleRoot bas.base θ hmax (T.map γ₀).1 = -(bas.baseSupp 0 + bas.baseSupp 1) := by
  refine ⟨fun e => ?_, ?_, ?_, ?_, ?_⟩
  · have := congrArg Subtype.val e
    rw [h₁, h₀] at this
    exact absurd (bas.baseSupportEquiv.injective (Option.some.inj this)) (by decide)
  · rw [h₁]; exact bas.coe_baseSupportEquiv_apply 1
  · rw [h₀]; exact bas.coe_baseSupportEquiv_apply 0
  · rw [hm₁, h₀]; exact bas.coe_baseSupportEquiv_apply 0
  · rw [hm₀, ← hθ]; rfl

include hγ

open Classical in
/-- The r-matrix with vectors on `±α₁`: the label `α₁` has the iterates `ϑ` and `ϑ²`. -/
theorem trigonometricRMatrix_two_steps (v : Dual ℂ H → g)
    (hv : ∀ φ, φ ≠ bas.baseSupp 1 → φ ≠ -bas.baseSupp 1 → v φ = 0)
    (ϑ : rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.target) (r₀ : H ⊗[ℂ] H)
    (n : ℕ) (hn : (bas.base.height θ).toNat + 1 = n) (u : ℂ) :
    trigonometricRMatrix T v ϑ r₀ u =
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ +
        (Complex.exp u - 1)⁻¹ • ∑ j ∈ Finset.range n,
          Complex.exp (j * u / n) • coxeterCasimir B bas.base v n (j : ZMod n) +
        ((Complex.exp (-(u / n)) •
              (v (-bas.baseSupp 1) ⊗ₜ[ℂ] iterateOn ϑ 1 (v (bas.baseSupp 1))) -
            Complex.exp (u / n) •
              (iterateOn ϑ 1 (v (bas.baseSupp 1)) ⊗ₜ[ℂ] v (-bas.baseSupp 1))) +
          (Complex.exp (-(u / n)) •
              (v (-bas.baseSupp 1) ⊗ₜ[ℂ] iterateOn ϑ 2 (v (bas.baseSupp 1))) -
            Complex.exp (u / n) •
              (iterateOn ϑ 2 (v (bas.baseSupp 1)) ⊗ₜ[ℂ] v (-bas.baseSupp 1)))) := by
  subst hn
  obtain ⟨hne, a₁, a₀, m₁, m₀⟩ := chain_values hθ T γ₁ γ₀ h₁ h₀ hm₁ hm₀
  have hli := bas.linearIndependent_baseSupp
  have hsum := T.sum_chain (K := ℂ) γ₁ γ₀ hne hγ a₁ a₀
  set c₁ : T.source → ℕ := fun γ => if γ = γ₁ then 1 else 0 with hc₁
  have hroot : ∑ γ, c₁ γ • extendedSimpleRoot bas.base θ hmax γ.1 = bas.baseSupp 1 := by
    rw [hsum, hc₁]; simp [hne.symm]
  have hd : ∑ γ, (c₁ γ : ℂ) = 1 := by
    rw [T.sum_pair_source γ₁ γ₀ hne hγ, hc₁]; simp [hne.symm]
  unfold trigonometricRMatrix
  dsimp only
  refine congrArg _ ?_
  rw [finsum_mem_eq_sum_of_subset _ (t := {((1 : ℕ), c₁), ((2 : ℕ), c₁)}),
    Finset.sum_pair (by simp)]
  · simp only [hroot, hd, one_mul]
  · rintro ⟨k, c⟩ ⟨⟨hk, -, hi⟩, hsupp⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    have hc : ∑ γ, c γ • extendedSimpleRoot bas.base θ hmax γ.1 = bas.baseSupp 1 ∨
        ∑ γ, c γ • extendedSimpleRoot bas.base θ hmax γ.1 = -bas.baseSupp 1 := by
      by_contra hcon
      rw [not_or] at hcon
      refine hsupp ?_
      dsimp only
      rw [hv _ (fun e => hcon.2 (neg_eq_iff_eq_neg.1 e)) (fun e => hcon.1 (neg_injective e)),
        zero_tmul, tmul_zero, smul_zero, smul_zero, sub_zero]
    obtain ⟨hk', rfl⟩ := T.chain_coeff_one hli γ₁ γ₀ hne hγ a₁ a₀ m₁ m₀ hc hk
      fun i h => (hi i h).imp fun _ hx => ⟨hx.1, hx.2.2⟩
    rcases hk' with rfl | rfl <;> simp [hc₁] <;> congr!
  · intro p hp
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hp
    have hsrc1 : IsSourceRoot hmax T.source (bas.baseSupp 1) :=
      ⟨⟨(bas.baseSupportEquiv 1).1, rfl⟩, c₁, hroot.symm⟩
    have hsrc0 : IsSourceRoot hmax T.source (bas.baseSupp 0) :=
      ⟨⟨(bas.baseSupportEquiv 0).1, rfl⟩, fun γ => if γ = γ₁ then 0 else 1, by
        rw [hsum]; simp [hne.symm]⟩
    have h1 := (T.mapsPow_chain hli γ₁ γ₀ hne hγ a₁ a₀ m₁ m₀).1
    rcases hp with rfl | rfl <;>
      refine ⟨by norm_num, ⟨(bas.baseSupportEquiv 1).1, hroot⟩, fun i hi => ?_⟩ <;>
      simp only at hi ⊢ <;> rw [hroot]
    · obtain rfl : i = 0 := by omega
      exact ⟨_, rfl, hsrc1⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact ⟨_, rfl, hsrc1⟩
      · exact ⟨_, h1, hsrc0⟩

/-- The r-matrix with vectors on `±(α₀ + α₁)`: this root of degree two has one iterate and the
weight `exp (∓ 2 u / h)`. -/
theorem trigonometricRMatrix_degree_two (v : Dual ℂ H → g)
    (hv : ∀ φ, φ ≠ bas.baseSupp 1 + bas.baseSupp 0 →
      φ ≠ -(bas.baseSupp 1 + bas.baseSupp 0) → v φ = 0)
    (ϑ : rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.target) (r₀ : H ⊗[ℂ] H)
    (n : ℕ) (hn : (bas.base.height θ).toNat + 1 = n) (u : ℂ) :
    trigonometricRMatrix T v ϑ r₀ u =
      TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀ +
        (Complex.exp u - 1)⁻¹ • ∑ j ∈ Finset.range n,
          Complex.exp (j * u / n) • coxeterCasimir B bas.base v n (j : ZMod n) +
        (Complex.exp (-(2 * u / n)) • (v (-(bas.baseSupp 1 + bas.baseSupp 0)) ⊗ₜ[ℂ]
            iterateOn ϑ 1 (v (bas.baseSupp 1 + bas.baseSupp 0))) -
          Complex.exp (2 * u / n) • (iterateOn ϑ 1 (v (bas.baseSupp 1 + bas.baseSupp 0)) ⊗ₜ[ℂ]
            v (-(bas.baseSupp 1 + bas.baseSupp 0)))) := by
  subst hn
  obtain ⟨hne, a₁, a₀, m₁, m₀⟩ := chain_values hθ T γ₁ γ₀ h₁ h₀ hm₁ hm₀
  have hroot : ∑ γ, (fun _ : T.source => 1) γ • extendedSimpleRoot bas.base θ hmax γ.1 =
      bas.baseSupp 1 + bas.baseSupp 0 := by
    rw [T.sum_chain (K := ℂ) γ₁ γ₀ hne hγ a₁ a₀, Nat.cast_one, one_smul, one_smul]
  have hd : ∑ γ : T.source, ((1 : ℕ) : ℂ) = 2 := by
    rw [T.sum_pair_source γ₁ γ₀ hne hγ]; norm_num
  unfold trigonometricRMatrix
  dsimp only
  refine congrArg _ ?_
  rw [finsum_mem_eq_sum_of_subset _ (t := {((1 : ℕ), fun _ : T.source => 1)}),
    Finset.sum_singleton]
  · simp only [hroot, hd]
  · rintro ⟨k, c⟩ ⟨⟨hk, -, hi⟩, hsupp⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq]
    have hc : ∑ γ, c γ • extendedSimpleRoot bas.base θ hmax γ.1 = bas.baseSupp 1 + bas.baseSupp 0 ∨
        ∑ γ, c γ • extendedSimpleRoot bas.base θ hmax γ.1 = -(bas.baseSupp 1 + bas.baseSupp 0) := by
      by_contra hcon
      rw [not_or] at hcon
      refine hsupp ?_
      dsimp only
      rw [hv _ (fun e => hcon.2 (neg_eq_iff_eq_neg.1 e)) (fun e => hcon.1 (neg_injective e)),
        zero_tmul, tmul_zero, smul_zero, smul_zero, sub_zero]
    exact T.chain_coeff_two bas.linearIndependent_baseSupp γ₁ γ₀ hne hγ a₁ a₀ m₁ m₀ hc hk
      fun i h => (hi i h).imp fun _ hx => ⟨hx.1, hx.2.2⟩
  · intro p hp
    obtain rfl : p = (1, fun _ => 1) := by simpa using hp
    have hθ' : bas.baseSupp 1 + bas.baseSupp 0 = (IsKilling.rootSystem H).root θ := by
      rw [hθ, add_comm]
    refine ⟨le_rfl, ⟨θ, hroot.trans hθ'⟩, fun i hi => ?_⟩
    obtain rfl : i = 0 := by simp only at hi; omega
    exact ⟨_, hroot, ⟨θ, hθ'⟩, fun _ => 1, hroot.symm⟩

end TwoSteps

/-- An example of the hypotheses of the two theorems, for any Chevalley generators of type `A₂`
and an invariant form pairing `f i` with `e i` to one: the triple `α₁ ↦ α₀ ↦ -(α₀ + α₁)`, whose
two subalgebras are everything, and the Coxeter number `3`.  `TypeATwo.exists_sl_three_basis`
gives such generators for `sl₃` with the trace form. -/
theorem exists_twoStepTriple {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {B : LinearMap.BilinForm ℂ g}
    {bas : LieAlgebra.Basis (Fin 2) H} (hA : bas.A = !![2, -1; -1, 2]) (hB : B.lieInvariant g)
    (hfe : ∀ i, B (bas.f i) (bas.e i) = 1) :
    ∃ (θ : H.root) (hmax : ∀ β : H.root, bas.base.height β ≤ bas.base.height θ)
      (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot bas.base θ hmax))
      (γ₁ γ₀ : T.source),
      (IsKilling.rootSystem H).root θ = bas.baseSupp 0 + bas.baseSupp 1 ∧
        γ₁.1 = some (bas.baseSupportEquiv 1) ∧ γ₀.1 = some (bas.baseSupportEquiv 0) ∧
        (∀ γ, γ = γ₁ ∨ γ = γ₀) ∧ (T.map γ₁).1 = γ₀.1 ∧ (T.map γ₀).1 = none ∧
        rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.source = ⊤ ∧
        rootSubalgebra (extendedSimpleRoot bas.base θ hmax) T.target = ⊤ ∧
        (bas.base.height θ).toNat + 1 = 3 := by
  classical
  obtain ⟨θ, hθ⟩ := TypeATwo.exists_root_add hA
  have hmax := TypeATwo.forall_height_le hA hθ
  have hnone : extendedSimpleRoot bas.base θ hmax none = -(bas.baseSupp 0 + bas.baseSupp 1) := by
    rw [← hθ]; rfl
  have h1 : extendedSimpleRoot bas.base θ hmax (some (bas.baseSupportEquiv 1)) = bas.baseSupp 1 :=
    bas.coe_baseSupportEquiv_apply 1
  have h0 : extendedSimpleRoot bas.base θ hmax (some (bas.baseSupportEquiv 0)) = bas.baseSupp 0 :=
    bas.coe_baseSupportEquiv_apply 0
  obtain ⟨T, γ₁, γ₀, e₁, e₀, hγ, hm₁, hm₀, hs, ht⟩ := TypeATwo.exists_chainTriple hA hB hfe
    (extendedSimpleRoot bas.base θ hmax)
    (fun h => absurd (bas.baseSupportEquiv.injective (Option.some.inj h)) (by decide))
    (Option.some_ne_none _) (Option.some_ne_none _) h1 h0 hnone
  exact ⟨θ, hmax, T, γ₁, γ₀, hθ, e₁, e₀, hγ, hm₁.trans e₀.symm, hm₀,
    TypeATwo.rootSubalgebra_eq_top bas _ hs.2 hs.1 h0 h1,
    TypeATwo.rootSubalgebra_eq_top_of_neg_add hA _ ht.1 ht.2 h0 hnone,
    by rw [TypeATwo.height_of_root_add bas hθ]; rfl⟩

/-! ## The source's tensors -/

section Source

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {B : LinearMap.BilinForm ℂ g}
  {b : (IsKilling.rootSystem H).Base} {θ : H.root} {v : Dual ℂ H → g} {c : ℂ}

/-- The component of degree `j` lies in `g_j ⊗ g_{-j}` for the grading by heights modulo `N`. -/
theorem coxeterCasimir_mem (hv : IsNormalisedRootVectors B H v) (N : ℕ) (j : ℤ) :
    coxeterCasimir B b v N (j : ZMod N) ∈ LinearMap.range
      (TensorProduct.map (heightPart b N j).subtype (heightPart b N (-j)).subtype) := by
  classical
  let := (IsKilling.rootSystem H).indexNeg
  have hmem : ∀ {x y : g}, x ∈ heightPart b N j → y ∈ heightPart b N (-j) →
      x ⊗ₜ[ℂ] y ∈ LinearMap.range
        (TensorProduct.map (heightPart b N j).subtype (heightPart b N (-j)).subtype) :=
    fun {x y} hx hy => ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, rfl⟩
  refine add_mem ?_ (sum_mem fun β _ => ?_)
  · split_ifs with h
    · have hj : (N : ℤ) ∣ j := (ZMod.intCast_zmod_eq_zero_iff_dvd j N).1 h
      generalize cartanCasimir B H = t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul x y =>
        refine hmem ?_ ?_ <;> refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ?_ ?_)
        · exact hj
        · exact x.2
        · exact (dvd_neg).2 hj
        · exact y.2
      | add s t hs ht => rw [map_add]; exact add_mem hs ht
    · exact zero_mem _
  · split_ifs with h
    · have hd : (N : ℤ) ∣ b.height β - j :=
        dvd_sub_comm.1 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 h)
      refine hmem (mem_heightPart_of_mem_rootSpace N β hd (hv β).1) ?_
      rw [← BelavinDrinfeldTriple.root_neg]
      refine mem_heightPart_of_mem_rootSpace N (-β) ?_ (hv (-β)).1
      rw [RootPairing.Base.height_reflectionPerm_self]
      rw [show -b.height β - -j = -(b.height β - j) by ring]
      exact dvd_neg.2 hd
    · exact zero_mem _

end Source

/-- For the data of the source the value is the source's r-matrix: it does not depend on the
normalised root vectors and it is a nondegenerate trigonometric solution. -/
theorem trigonometricRMatrix_source {g : Type} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g}
    {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (IsKilling.rootSystem H).Base}
    {θ : H.root} {E F : Option b.support → g} (hB : B.Nondegenerate) (hBs : B.IsSymm)
    (hBi : B.lieInvariant g) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) {v v' : Dual ℂ H → g}
    (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
      rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) {r₀ : H ⊗[ℂ] H}
    (hv : IsNormalisedRootVectors B H v) (hv' : IsNormalisedRootVectors B H v')
    (hϑ : IsTripleIsomorphism T E F ϑ) (hr₀ : IsCompatibleCartanPart T r₀) :
    trigonometricRMatrix T v ϑ r₀ = trigonometricRMatrix T v' ϑ r₀ ∧
      IsDifferenceYangBaxterSolution (trigonometricRMatrix T v ϑ r₀) Set.univ ∧
      IsNondegenerateOn (trigonometricRMatrix T v ϑ r₀) Set.univ ∧
      IsTrigonometric (trigonometricRMatrix T v ϑ r₀) :=
  ⟨trigonometricRMatrix_independent T v v' ϑ r₀ hv hv',
    trigonometricRMatrix_isSolution hB hBs hBi hθ hEF T v ϑ r₀ hv hϑ hr₀⟩

-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The r-matrix of the example is a nondegenerate trigonometric solution. -/
theorem trigonometricRMatrix_isSolution_sl2 :
    IsDifferenceYangBaxterSolution (trigonometricRMatrix triple rootVector isom cartanPart)
        Set.univ ∧
      IsNondegenerateOn (trigonometricRMatrix triple rootVector isom cartanPart) Set.univ ∧
      IsTrigonometric (trigonometricRMatrix triple rootVector isom cartanPart) :=
  trigonometricRMatrix_isSolution (nondegenerate_traceForm ℂ) (isSymm_traceForm ℂ)
    (lieInvariant_traceForm ℂ)
    top₂_highest
    labels_vectors triple rootVector isom cartanPart rootVector_normalised
    isom_isTripleIsomorphism cartanPart_compatible


-- The two instance paths on the Cartan subalgebra are costly to unify.
set_option maxHeartbeats 800000 in
/-- The r-matrix of the example is periodic up to an automorphism. -/
theorem trigonometricRMatrix_periodic_sl2 :
    ∃ (p : ℂ) (A : g₂ ≃ₗ⁅ℂ⁆ g₂), p ≠ 0 ∧
      (fun u => trigonometricRMatrix triple rootVector isom cartanPart (u + p))
        =ᶠ[Filter.codiscrete ℂ] fun u => LinearMap.rTensor g₂ (A : g₂ →ₗ[ℂ] g₂)
          (trigonometricRMatrix triple rootVector isom cartanPart u) := by
  obtain ⟨h1, h2, h3⟩ := trigonometricRMatrix_isSolution_sl2
  obtain ⟨p, A, hp, -, hA⟩ := h3.exists_translate h1 h2
  exact ⟨p, A, hp, hA⟩

/-! ## Equivalence -/

/-- Equivalence is symmetric and, through a map meromorphic on the plane, transitive. -/
theorem equivalent_symm_trans {r r' r'' : ℂ → g₂ ⊗[ℂ] g₂} :
    (IsHolomorphicallyEquivalent r r' → IsHolomorphicallyEquivalent r' r) ∧
      (IsHolomorphicallyEquivalent r r' → IsHolomorphicallyEquivalent r' r'' →
        IsMeromorphicMapOn r' Set.univ → IsHolomorphicallyEquivalent r r'') :=
  ⟨fun h => LieAlgebra.IsHolomorphicallyEquivalent.symm h,
    fun h h' hm => LieAlgebra.IsHolomorphicallyEquivalent.trans h h' hm⟩

/-- Scaling by nonzero constants and changing the variable give equivalent maps. -/
theorem equivalent_scale (r : ℂ → g₂ ⊗[ℂ] g₂) (c μ : ℂ) (hc : c ≠ 0) (hμ : μ ≠ 0) :
    IsHolomorphicallyEquivalent r fun z => c • r (μ * z) :=
  ⟨c, μ, fun _ => LieEquiv.refl, hc, hμ, fun x ξ => differentiable_const (c := ξ x),
    fun u v _ _ => by
      change c • r (μ * (u - v)) =
        c • TensorProduct.map LinearMap.id LinearMap.id (r (μ * (u - v)))
      rw [TensorProduct.map_id]
      rfl⟩

/-- The conjugation by a diagonal matrix. -/
def torus (a : ℂˣ) : g₂ ≃ₗ⁅ℂ⁆ g₂ where
  toFun x := ⟨!![x.1 0 0, a * x.1 0 1; (a⁻¹ : ℂˣ) * x.1 1 0, x.1 1 1], by
    change Matrix.trace !![x.1 0 0, (a : ℂ) * x.1 0 1; (a⁻¹ : ℂˣ) * x.1 1 0, x.1 1 1] = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simpa [Matrix.trace, Fin.sum_univ_two] using h⟩
  invFun x := ⟨!![x.1 0 0, (a⁻¹ : ℂˣ) * x.1 0 1; a * x.1 1 0, x.1 1 1], by
    change Matrix.trace !![x.1 0 0, (a⁻¹ : ℂˣ) * x.1 0 1; (a : ℂ) * x.1 1 0, x.1 1 1] = 0
    have h : Matrix.trace x.1 = 0 := x.2
    simpa [Matrix.trace, Fin.sum_univ_two] using h⟩
  left_inv x := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv x := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' x y := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add]
  map_smul' c x := Subtype.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_left_comm]
  map_lie' {x y} := Subtype.ext <| by
    change _ = (!![x.1 0 0, a * x.1 0 1; (a⁻¹ : ℂˣ) * x.1 1 0, x.1 1 1] *
        !![y.1 0 0, a * y.1 0 1; (a⁻¹ : ℂˣ) * y.1 1 0, y.1 1 1] -
      !![y.1 0 0, a * y.1 0 1; (a⁻¹ : ℂˣ) * y.1 1 0, y.1 1 1] *
        !![x.1 0 0, a * x.1 0 1; (a⁻¹ : ℂˣ) * x.1 1 0, x.1 1 1] : Matrix (Fin 2) (Fin 2) ℂ)
    have ha : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination (x.1 1 0 * y.1 0 1 - x.1 0 1 * y.1 1 0) * ha |
        linear_combination (x.1 0 1 * y.1 1 0 - x.1 1 0 * y.1 0 1) * ha

/-- The entries of a conjugated matrix. -/
theorem torus_val (a : ℂˣ) (x : g₂) :
    (torus a x).1 = !![x.1 0 0, a * x.1 0 1; (a⁻¹ : ℂˣ) * x.1 1 0, x.1 1 1] :=
  rfl

/-- The two arguments of the automorphisms differ: `e ⊗ f` becomes `exp (u - v) • e ⊗ f`. -/
theorem equivalent_torus :
    IsHolomorphicallyEquivalent (fun _ => e ℂ ⊗ₜ[ℂ] f ℂ)
      fun z => Complex.exp z • (e ℂ ⊗ₜ[ℂ] f ℂ) := by
  refine ⟨1, 1, fun u => torus (Units.mk0 (Complex.exp u) (Complex.exp_ne_zero u)), one_ne_zero,
    one_ne_zero, fun x ξ => ?_, fun u v _ _ => ?_⟩
  · have hx : ∀ u, torus (Units.mk0 (Complex.exp u) (Complex.exp_ne_zero u)) x =
        x.1 0 0 • h ℂ + (Complex.exp u * x.1 0 1) • e ℂ + (Complex.exp (-u) * x.1 1 0) • f ℂ := by
      intro u
      have h1 : x.1 1 1 = -x.1 0 0 := val_one_one ℂ x
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [torus_val, h, e, f, val_single, val_singleSubSingle, h1, Complex.exp_neg]
    simp only [hx, map_add, map_smul, smul_eq_mul]
    fun_prop
  · rw [one_smul, one_mul, TensorProduct.map_tmul]
    have he : torus (Units.mk0 (Complex.exp u) (Complex.exp_ne_zero u)) (e ℂ) =
        Complex.exp u • e ℂ := by
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [torus_val, e, val_single]
    have hf : torus (Units.mk0 (Complex.exp v) (Complex.exp_ne_zero v)) (f ℂ) =
        Complex.exp (-v) • f ℂ := by
      refine Subtype.ext ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [torus_val, f, val_single, Complex.exp_neg]
    change _ = torus _ (e ℂ) ⊗ₜ[ℂ] torus _ (f ℂ)
    rw [he, hf, TensorProduct.smul_tmul_smul, ← Complex.exp_add, sub_eq_add_neg]

/-- The product of two entries. -/
def entry₀₁ : g₂ ⊗[ℂ] g₂ →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap ℂ ℂ 0 1 ∘ₗ g₂.incl.toLinearMap)
    (Matrix.entryLinearMap ℂ ℂ 0 1 ∘ₗ g₂.incl.toLinearMap)

/-- A nonzero tensor is not equivalent to zero, in either order. -/
theorem not_equivalent_zero :
    ¬IsHolomorphicallyEquivalent (fun _ => (0 : g₂ ⊗[ℂ] g₂)) (fun _ => e ℂ ⊗ₜ[ℂ] e ℂ) ∧
      ¬IsHolomorphicallyEquivalent (fun _ => e ℂ ⊗ₜ[ℂ] e ℂ) (fun _ => (0 : g₂ ⊗[ℂ] g₂)) := by
  have h1 : entry₀₁ (e ℂ ⊗ₜ[ℂ] e ℂ) = 1 := by simp [entry₀₁, e, val_single]
  have reg : ∀ (t : g₂ ⊗[ℂ] g₂) (u : ℂ), IsRegularAt (fun _ : ℂ => t) u :=
    fun t u φ => analyticAt_const
  constructor <;> rintro ⟨c, μ, φ, hc, -, -, h⟩
  · have := congrArg entry₀₁ (h 0 0 (reg _ _) (reg _ _))
    rw [h1, map_zero, smul_zero, map_zero] at this
    exact one_ne_zero this
  · have h0 := h 0 0 (reg _ _) (reg _ _)
    have h2 := congrArg
      (TensorProduct.map ((φ 0).symm : g₂ →ₗ[ℂ] g₂) ((φ 0).symm : g₂ →ₗ[ℂ] g₂)) h0
    rw [map_zero, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul] at h2
    have h3 : c • (e ℂ ⊗ₜ[ℂ] e ℂ) = 0 := by
      rw [h2]
      congr 2 <;> exact ((φ 0).symm_apply_apply _).symm
    have := congrArg entry₀₁ h3
    rw [map_smul, h1, map_zero, smul_eq_mul, mul_one] at this
    exact hc this

/-- An exponential factor cannot be removed from `e ⊗ e`: the variable is rescaled by a nonzero
number and the same automorphisms act in both legs. -/
theorem not_equivalent_exp :
    ¬IsHolomorphicallyEquivalent (fun z => Complex.exp z • (e ℂ ⊗ₜ[ℂ] e ℂ))
      (fun _ => e ℂ ⊗ₜ[ℂ] e ℂ) := by
  rintro ⟨c, μ, φ, hc, hμ, -, h⟩
  have h1 : entry₀₁ (e ℂ ⊗ₜ[ℂ] e ℂ) = 1 := by simp [entry₀₁, e, val_single]
  let a : ℂ → ℂ := fun u => (φ u (e ℂ)).1 0 1
  have reg : ∀ u : ℂ, IsRegularAt (fun z : ℂ => Complex.exp z • (e ℂ ⊗ₜ[ℂ] e ℂ)) u := by
    intro u ξ
    simp only [map_smul, smul_eq_mul]
    exact (Complex.differentiable_exp.analyticAt u).mul analyticAt_const
  have key : ∀ u v : ℂ, 1 = c * (Complex.exp (μ * (u - v)) * (a u * a v)) := by
    intro u v
    have := congrArg entry₀₁ (h u v (fun ξ => analyticAt_const) (reg _))
    rw [h1, map_smul, map_smul, map_smul, TensorProduct.map_tmul] at this
    simpa [entry₀₁, a] using this
  let t : ℂ := (Real.pi : ℂ) * Complex.I / (2 * μ)
  have k1 := key t 0
  have k2 := key 0 t
  rw [sub_zero] at k1
  rw [zero_sub, mul_neg, Complex.exp_neg, mul_comm (a 0)] at k2
  have hne : Complex.exp (μ * t) ≠ 0 := Complex.exp_ne_zero _
  have hsq : Complex.exp (μ * t) * Complex.exp (μ * t) = 1 := by
    have hA : c * (a t * a 0) ≠ 0 := by
      intro h0
      have : (1 : ℂ) = 0 := by rw [k1]; linear_combination Complex.exp (μ * t) * h0
      exact one_ne_zero this
    field_simp at k2
    refine mul_left_cancel₀ hA ?_
    linear_combination Complex.exp (μ * t) * (-k1) + k2
  rw [← Complex.exp_add, show μ * t + μ * t = Real.pi * Complex.I from by
    simp only [t]; field_simp; ring, Complex.exp_pi_mul_I] at hsq
  norm_num at hsq

end LieAlgebra.BelavinDrinfeld.TrigonometricSanity

/-! ### Solutions that are left out -/

namespace ComparisonTheorems.TrigonometricSanity

open LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld FurtherNotions.OuterExample
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The traceless matrices of size three form a simple Lie algebra. -/
theorem isSimple_sl_three : IsSimple ℂ (sl (Fin 3) ℂ) := SlTrace.isSimple_sl 1

attribute [local instance] isSimple_sl_three

/-- The fixed vectors of the automorphism form a line, so they contain no image of a Cartan
subalgebra, which has dimension two. -/
theorem exists_isCartanSubalgebra_forall_twist_ne :
    ∃ H : LieSubalgebra ℂ (sl (Fin 3) ℂ), H.IsCartanSubalgebra ∧
      ∀ φ : sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ, ∃ x ∈ H, twist (φ x) ≠ φ x := by
  obtain ⟨H, bas, -⟩ := TypeATwo.exists_sl_three_basis
  refine ⟨H, bas.isCartanSubalgebra, fun φ => ?_⟩
  by_contra! hφ
  let f : H →ₗ[ℂ] Submodule.span ℂ {D} :=
    ((φ : sl (Fin 3) ℂ →ₗ[ℂ] sl (Fin 3) ℂ) ∘ₗ H.incl.toLinearMap).codRestrict _
      fun x => twist_eq_self_iff.1 (hφ x x.2)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy =>
    Subtype.ext (φ.injective (congrArg Subtype.val hxy))
  have hge := bas.linearIndependent_baseSupp.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq, Fintype.card_fin] at hge
  have := finrank_span_singleton (K := ℂ) D_ne_zero
  omega

/-- The solutions of twisted diagrams are left out: on the traceless matrices of size three there is
a nondegenerate trigonometric solution that is not equivalent to the r-matrix of any triple of the
extended diagram, whatever the form, the Cartan subalgebra, its base and the other data. -/
theorem exists_solution_of_no_triple : ∃ r : ℂ → sl (Fin 3) ℂ ⊗[ℂ] sl (Fin 3) ℂ,
    IsDifferenceYangBaxterSolution r Set.univ ∧ IsNondegenerateOn r Set.univ ∧ IsTrigonometric r ∧
      ∀ (B : LinearMap.BilinForm ℂ (sl (Fin 3) ℂ)), B.Nondegenerate → B.IsSymm →
        B.lieInvariant (sl (Fin 3) ℂ) →
      ∀ (H : LieSubalgebra ℂ (sl (Fin 3) ℂ)) [H.IsCartanSubalgebra] (b : (rootSystem H).Base)
        (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
        (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (E F : Option b.support → sl (Fin 3) ℂ) (e : Dual ℂ H → sl (Fin 3) ℂ)
        (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e → IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
        ¬IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) :=
  exists_isCartanSubalgebra_forall_twist_ne.elim fun H ⟨_, hH⟩ =>
    (FurtherTheorems.TwistedTrigonometric.exists_twisted_solution twist (by norm_num)
      (LinearMap.ext fun x => (Module.End.pow_apply _ 6 x).trans
        (iterate_apply_of_lieSpan_eq_top twist ω_pow_six lieSpan_eq_top x))
      (fun x y hx hy => lie_line (twist_eq_self_iff.1 hx) (twist_eq_self_iff.1 hy)) hH).imp
    fun r h => ⟨h.1, h.2.1, h.2.2.1, fun B hB hs hi H _ b θ hθ T E F e ϑ r₀ he hϑ =>
      h.2.2.2 B hB hs hi H b θ hθ E F hϑ.2.2.1 T e ϑ r₀ he hϑ⟩

end ComparisonTheorems.TrigonometricSanity

end
