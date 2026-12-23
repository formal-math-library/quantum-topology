/-
Multilinear functionals of boundary fields are given by distributional forms.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Distributional
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.DistributionalForm
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Multidegree
import Canon.Lemmas.Manifold.DeRhamHomotopy.Core
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# The kernel theorem for the two parts of the boundary

Let `M` be a polarised manifold.  A functional of `m₁` fields on `∂₁M` and `m₂` fields on `∂₂M`, of
all degrees, that is linear and continuous in each field is given by one distributional form on the
manifold `(∂₁M)^m₁ × (∂₂M)^m₂`.

## Main results

* `BVBFV.exists_distributionalForm`: the kernel theorem.
* `BVBFV.tendsto_boundaryProduct`: the values of a distributional form are continuous in each field.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold Published3 Published3.DeRhamForms TopologicalSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.DeRhamForms

universe u v

variable {E E' E'' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {X Y Z : Type v}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' ∞ Y] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [IsManifold I'' ∞ Z]

/-- The pull-back of a pull-back is the pull-back along the composition. -/
theorem pullback_pullback_of (f : C^∞⟮I, X; I', Y⟯) (g : C^∞⟮I', Y; I'', Z⟯) {q : ℕ}
    (η : smoothForms I'' Z q) :
    pullback f (pullback g (of I'' Z q η)) = pullback (g.comp f) (of I'' Z q η) := by
  rw [pullback_of, pullback_of, pullback_of]
  exact congrArg (of I X q) (Subtype.ext (pullback_comp (g.contMDiff.mdifferentiable (by simp))
    (f.contMDiff.mdifferentiable (by simp)) η.1).symm)

end Published3.DeRhamForms

namespace BVBFV

open Kernel

variable {n : ℕ} {P : PolarisedManifold n} {m₁ m₂ : ℕ}

/-- The inclusion of `(∂₁M)^m₁ × (∂₂M)^m₂` into a power of the boundary. -/
def BoundaryPower.inclusion (P : PolarisedManifold n) (m₁ m₂ : ℕ) :
    C^∞⟮boundaryPowerModel n m₁ m₂, BoundaryPower P m₁ m₂;
      ModelWithCorners.pi fun _ : Fin (m₁ + m₂) => 𝓡 n, Fin (m₁ + m₂) → P.N⟯ :=
  ⟨fun z k => BoundaryPower.point (finSumFinEquiv.symm k) z,
    ComplementaryLemmas.contMDiff_pi.2 fun k => (BoundaryPower.point (finSumFinEquiv.symm k)).contMDiff⟩

/-- A boundary field as a smooth form on the boundary. -/
def fieldForm (x : (boundaryFields P).Point) : smoothForms (𝓡 n) P.N (boundaryDegree x.1) :=
  ⟨stateFieldForm x.1 x.2, isSmoothForm_boundaryForm x.1 x.2⟩

/-- A boundary field in the algebra of forms on the boundary. -/
def fieldElement (x : (boundaryFields P).Point) : DeRhamForms (𝓡 n) P.N :=
  of (𝓡 n) P.N (boundaryDegree x.1) (fieldForm x)

theorem map_boundaryFactors {α : Type*} (g : Fin m₁ ⊕ Fin m₂ → α) :
    (boundaryFactors m₁ m₂).map g = List.ofFn fun k => g (finSumFinEquiv.symm k) := by
  rw [boundaryFactors, List.map_append, List.map_map, List.map_map, List.ofFn_add,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map]
  exact congrArg₂ _
    (congrArg List.ofFn (funext fun i => congrArg g (finSumFinEquiv_symm_apply_castAdd i).symm))
    (congrArg List.ofFn (funext fun i => congrArg g (finSumFinEquiv_symm_apply_natAdd i).symm))

/-- The product of boundary fields is the pull-back of the product on a power of the boundary. -/
theorem boundaryProduct_eq (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) :
    boundaryProduct y = DeRhamForms.pullback (BoundaryPower.inclusion P m₁ m₂)
      (List.ofFn fun k => DeRhamForms.pullback (factor n P.N k)
        (fieldElement (y (finSumFinEquiv.symm k)))).prod := by
  rw [boundaryProduct, map_boundaryFactors, map_list_prod, List.map_ofFn]
  exact congrArg (fun l => (List.ofFn l).prod)
    (funext fun k =>
      (pullback_pullback_of (BoundaryPower.inclusion P m₁ m₂) (factor n P.N k) _).symm)

/-- The values of a distributional form are continuous in each boundary field. -/
theorem tendsto_boundaryProduct {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F]
    {γ : DeRhamForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) →ₗ[ℝ] F}
    (hγ : γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) F)
    (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) (a : Fin m₁ ⊕ Fin m₂)
    (i : (boundaryFields P).Index) (b : ℕ → (boundaryFields P).space i)
    (hb : TendsToZeroSmoothly fun j => stateFieldForm i (b j)) :
    Tendsto (fun j => γ (boundaryProduct (Function.update y a ⟨i, b j⟩))) atTop (𝓝 0) := by
  suffices h : ∀ (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) (i : (boundaryFields P).Index),
      i = (y a).1 → ∀ b : ℕ → (boundaryFields P).space i,
        TendsToZeroSmoothly (fun j => stateFieldForm i (b j)) →
          Tendsto (fun j => γ (boundaryProduct (Function.update y a ⟨i, b j⟩))) atTop (𝓝 0) by
    simpa only [Function.update_idem] using
      h (Function.update y a ⟨i, 0⟩) i (by rw [Function.update_self]) b hb
  clear! y i
  rintro y _ rfl b hb
  obtain ⟨k, rfl⟩ := finSumFinEquiv.symm.surjective a
  have := boundaryless_power n (m₁ + m₂)
  have := boundaryless_power n m₁
  have := boundaryless_power n m₂
  let β (v : Fin (m₁ + m₂)) := fieldForm (y (finSumFinEquiv.symm v))
  let θ (j : ℕ) : ∀ v, smoothForms (𝓡 n) P.N (boundaryDegree (y (finSumFinEquiv.symm v)).1) :=
    Function.update β k (fieldForm ⟨_, b j⟩)
  let η (j : ℕ) : PowerForms n (m₁ + m₂) P.N _ :=
    ⟨productForm fun v => (θ j v).1, isSmoothForm_productForm fun v => (θ j v).2⟩
  have hη : Tendsto η atTop (𝓝 0) := FormSpace.tendsto_iff.2
    (tendsto_productForm β k (fun j => fieldForm ⟨_, b j⟩) (tendsToZeroSmoothly_iff.1 hb))
  have h (j : ℕ) : boundaryProduct (Function.update y (finSumFinEquiv.symm k) ⟨_, b j⟩) =
      of _ _ _ (FormSpace.pullbackLinear _ (BoundaryPower.inclusion P m₁ m₂).contMDiff (η j)) := by
    rw [boundaryProduct_eq]
    refine Eq.trans (congrArg _ ?_) (pullback_of (η j))
    rw [← prod_pullback_factor]
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun v => congrArg _ ?_)
    obtain rfl | hv := eq_or_ne v k
    · simp only [θ, Function.update_self]
      rfl
    · simp only [θ, Function.update_of_ne hv,
        Function.update_of_ne (finSumFinEquiv.symm.injective.ne hv)]
      rfl
  have h0 := map_zero ((γ ∘ₗ of _ _ (∑ v, boundaryDegree (y (finSumFinEquiv.symm v)).1)) ∘ₗ
    FormSpace.pullbackLinear _ (BoundaryPower.inclusion P m₁ m₂).contMDiff)
  simp only [h]
  rw [← h0]
  exact (((hγ _).comp (FormSpace.continuous_pullbackLinear
    (BoundaryPower.inclusion P m₁ m₂).contMDiff)).tendsto 0).comp hη

open Classical in
/-- The map of the boundary to an open and closed part that fixes it and is constant off it. -/
def partRetraction {U : Opens P.N} (hU : IsClosed (U : Set P.N)) (u : U) :
    C^∞⟮𝓡 n, P.N; 𝓡 n, U⟯ :=
  ⟨fun x => if h : x ∈ U then ⟨x, h⟩ else u, contMDiff_opens_iff.2 fun x => by
    by_cases hx : x ∈ U
    · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem (U.isOpen.mem_nhds hx)
        fun y hy => congrArg Subtype.val (dif_pos hy))
    · exact (contMDiffAt_const (c := (u : P.N))).congr_of_eventuallyEq
        (eventually_of_mem (hU.isOpen_compl.mem_nhds hx)
          fun y hy => congrArg Subtype.val (dif_neg hy))⟩

/-- The inclusion of an open part of the boundary. -/
def partInclusion (U : Opens P.N) : C^∞⟮𝓡 n, U; 𝓡 n, P.N⟯ := ⟨Subtype.val, contMDiff_subtype_val⟩

/-- A field on a part of the boundary is the restriction of its pull-back by the retraction. -/
theorem restrictForm_pullback {U : Opens P.N} (hU : IsClopen (U : Set P.N)) (u : U) {q : ℕ}
    (β : formsOn P U q) :
    restrictForm hU q (pullbackForm ((partInclusion U).comp (partRetraction hU.isClosed u)) q
      ⟨β.1, β.2.1⟩) = β := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ U
  · refine (congrArg (· • _) (if_pos hz)).trans ((one_smul ℝ _).trans ?_)
    refine (pullback_congr (eventually_of_mem (U.isOpen.mem_nhds hz) fun x hx => ?_) β.1).trans
      (congrFun (pullback_id β.1) z)
    exact congrArg Subtype.val (dif_pos hx)
  · exact (congrArg (· • _) (if_neg hz)).trans ((zero_smul ℝ _).trans (β.2.2 z hz).symm)

/-- The map of a power of the boundary to `(∂₁M)^m₁ × (∂₂M)^m₂` that is the retraction on every
factor. -/
def boundaryRetraction (z : BoundaryPower P m₁ m₂) :
    C^∞⟮ModelWithCorners.pi fun _ : Fin (m₁ + m₂) => 𝓡 n, Fin (m₁ + m₂) → P.N;
      boundaryPowerModel n m₁ m₂, BoundaryPower P m₁ m₂⟯ :=
  ⟨fun x =>
      (fun i => partRetraction P.isClopen_aPart.isClosed (z.1 i) (x (finSumFinEquiv (.inl i))),
        fun j =>
          partRetraction P.isClopen_aPart.compl.isClosed (z.2 j) (x (finSumFinEquiv (.inr j)))),
    (ComplementaryLemmas.contMDiff_pi.2 fun i => (partRetraction _ (z.1 i)).contMDiff.comp
      (ComplementaryLemmas.contMDiff_eval _)).prodMk
    (ComplementaryLemmas.contMDiff_pi.2 fun j => (partRetraction _ (z.2 j)).contMDiff.comp
      (ComplementaryLemmas.contMDiff_eval _))⟩

/-- The retraction of the boundary to the part of a factor. -/
def factorRetraction (z : BoundaryPower P m₁ m₂) : Fin m₁ ⊕ Fin m₂ → C^∞⟮𝓡 n, P.N; 𝓡 n, P.N⟯
  | .inl i => (partInclusion P.firstPart).comp (partRetraction P.isClopen_aPart.isClosed (z.1 i))
  | .inr j =>
    (partInclusion P.secondPart).comp (partRetraction P.isClopen_aPart.compl.isClosed (z.2 j))

theorem point_comp_retraction (z : BoundaryPower P m₁ m₂) (a : Fin m₁ ⊕ Fin m₂) :
    (BoundaryPower.point a).comp (boundaryRetraction z) =
      (factorRetraction z a).comp (factor n P.N (finSumFinEquiv a)) := by
  rcases a with i | j <;> rfl

/-- The product of the pull-backs of boundary fields by the retraction. -/
theorem pullback_boundaryProduct (z : BoundaryPower P m₁ m₂)
    (y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) :
    DeRhamForms.pullback (boundaryRetraction z) (boundaryProduct y) =
      (List.ofFn fun k => DeRhamForms.pullback (factor n P.N k) (of (𝓡 n) P.N _
        (pullbackForm (factorRetraction z (finSumFinEquiv.symm k)) _
          (fieldForm (y (finSumFinEquiv.symm k)))))).prod := by
  rw [boundaryProduct, map_boundaryFactors, map_list_prod, List.map_ofFn]
  refine congrArg (fun l => (List.ofFn l).prod) (funext fun k => ?_)
  have h1 := pullback_pullback_of (boundaryRetraction z)
    (BoundaryPower.point (finSumFinEquiv.symm k)) (fieldForm (y (finSumFinEquiv.symm k)))
  have h2 := pullback_pullback_of (factor n P.N k) (factorRetraction z (finSumFinEquiv.symm k))
    (fieldForm (y (finSumFinEquiv.symm k)))
  have h3 := point_comp_retraction z (finSumFinEquiv.symm k)
  rw [Equiv.apply_symm_apply] at h3
  rw [h3] at h1
  rw [pullback_of] at h2
  exact h1.trans h2.symm

/-- The kind of the boundary fields of degree `q` on the part of a factor. -/
def factorIndex (P : PolarisedManifold n) : Fin m₁ ⊕ Fin m₂ → ℕ → (boundaryFields P).Index
  | .inl _, q => Sum.inl q
  | .inr _, q => Sum.inr q

/-- The restriction of forms on the boundary to the part of a factor. -/
def factorRestriction : ∀ (a : Fin m₁ ⊕ Fin m₂) (q : ℕ),
    smoothForms (𝓡 n) P.N q →ₗ[ℝ] (boundaryFields P).space (factorIndex P a q)
  | .inl _, q => restrictForm P.isClopen_aPart q
  | .inr _, q => restrictForm P.isClopen_aPart.compl q

theorem factorRestriction_pullback (z : BoundaryPower P m₁ m₂) {a : Fin m₁ ⊕ Fin m₂}
    {x : (boundaryFields P).Point} (h : x.1.isLeft = a.isLeft) :
    (⟨factorIndex P a _, factorRestriction a _
      (pullbackForm (factorRetraction z a) _ (fieldForm x))⟩ : (boundaryFields P).Point) = x := by
  rcases a with i | j <;> rcases x with ⟨q | q, β⟩
  · exact congrArg (Sigma.mk _) (restrictForm_pullback P.isClopen_aPart (z.1 i) β)
  · cases h
  · cases h
  · exact congrArg (Sigma.mk _) (restrictForm_pullback P.isClopen_aPart.compl (z.2 j) β)

/-- The restriction is continuous along sequences that tend to zero. -/
theorem tendsToZeroSmoothly_factorRestriction (a : Fin m₁ ⊕ Fin m₂) {q : ℕ}
    {β : ℕ → smoothForms (𝓡 n) P.N q} (h : TendsToZeroSmoothly fun j => (β j).1) :
    TendsToZeroSmoothly fun j =>
      stateFieldForm (factorIndex P a q) (factorRestriction a q (β j)) := by
  rcases a with _ | _
  · exact tendsToZeroSmoothly_restrictForm P.isClopen_aPart h
  · exact tendsToZeroSmoothly_restrictForm P.isClopen_aPart.compl h

/-- If a part of the boundary is empty, the fields on it are zero. -/
theorem exists_eq_zero_of_isEmpty [h : IsEmpty (BoundaryPower P m₁ m₂)]
    {y : Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point} (hy : ∀ a, (y a).1.isLeft = a.isLeft) :
    ∃ a, (y a).2 = 0 := by
  rw [isEmpty_prod, isEmpty_pi, isEmpty_pi] at h
  obtain ⟨i, hi⟩ | ⟨i, hi⟩ := h
  · refine ⟨.inl i, ?_⟩
    obtain ⟨⟨q | q, v⟩, hx⟩ : ∃ x, x = y (.inl i) := ⟨_, rfl⟩
    · rw [← hx]
      exact Subtype.ext (funext fun x => v.2.2 x fun hx => hi.elim ⟨x, hx⟩)
    · cases hx ▸ hy (.inl i)
  · refine ⟨.inr i, ?_⟩
    obtain ⟨⟨q | q, v⟩, hx⟩ : ∃ x, x = y (.inr i) := ⟨_, rfl⟩
    · cases hx ▸ hy (.inr i)
    · rw [← hx]
      exact Subtype.ext (funext fun x => v.2.2 x fun hx => hi.elim ⟨x, hx⟩)

/-- **The kernel theorem for the two parts of the boundary.**  A functional of `m₁` fields on `∂₁M`
and `m₂` fields on `∂₂M` that is linear and continuous in each field is given by a distributional
form on `(∂₁M)^m₁ × (∂₂M)^m₂`, the same for fields of all degrees. -/
theorem exists_distributionalForm (B : (Fin m₁ ⊕ Fin m₂ → (boundaryFields P).Point) → ℂ)
    (hadd : ∀ y a i (v v' : (boundaryFields P).space i), B (Function.update y a ⟨i, v + v'⟩) =
      B (Function.update y a ⟨i, v⟩) + B (Function.update y a ⟨i, v'⟩))
    (hsmul : ∀ y a i (c : ℝ) (v : (boundaryFields P).space i),
      B (Function.update y a ⟨i, c • v⟩) = c • B (Function.update y a ⟨i, v⟩))
    (hlim : ∀ y a i (b : ℕ → (boundaryFields P).space i),
      TendsToZeroSmoothly (fun j => stateFieldForm i (b j)) →
        Tendsto (fun j => B (Function.update y a ⟨i, b j⟩)) atTop (𝓝 0)) :
    ∃ γ ∈ distributionalForms (boundaryPowerModel n m₁ m₂) (BoundaryPower P m₁ m₂) ℂ,
      ∀ y, (∀ a, (y a).1.isLeft = a.isLeft) → γ (boundaryProduct y) = B y := by
  obtain hz | ⟨⟨z⟩⟩ := isEmpty_or_nonempty (BoundaryPower P m₁ m₂)
  · refine ⟨0, zero_mem _, fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := exists_eq_zero_of_isEmpty hy
    have h := hsmul y a (y a).1 0 0
    rw [smul_zero, zero_smul, ← ha] at h
    exact (h.symm.trans (congrArg B (Function.update_eq_self a y)))
  · let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
    let F (d : Fin (m₁ + m₂) → ℕ) (β : ∀ k, smoothForms (𝓡 n) P.N (d k)) (a : Fin m₁ ⊕ Fin m₂) :
        (boundaryFields P).Point := ⟨factorIndex P a _, factorRestriction a _ (β (e a))⟩
    have hF (d β a) (x : smoothForms (𝓡 n) P.N (d (e a))) : F d (Function.update β (e a) x) =
        Function.update (F d β) a ⟨factorIndex P a _, factorRestriction a _ x⟩ := by
      funext a'
      obtain rfl | h := eq_or_ne a' a
      · simp only [F, Function.update_self]
      · simp only [F, Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]
    let B' (d : Fin (m₁ + m₂) → ℕ) : MultilinearMap ℝ (fun k => smoothForms (𝓡 n) P.N (d k)) ℂ :=
      { toFun := fun β => B (F d β)
        map_update_add' := fun β p a a' => by
          rename_i inst
          rw [Subsingleton.elim inst (instDecidableEqFin _)]
          obtain ⟨p, rfl⟩ := e.surjective p
          simp only [hF, map_add, hadd]
        map_update_smul' := fun β p c a => by
          rename_i inst
          rw [Subsingleton.elim inst (instDecidableEqFin _)]
          obtain ⟨p, rfl⟩ := e.surjective p
          simp only [hF, map_smul, hsmul] }
    obtain ⟨γ, hγ, hB⟩ := exists_current_forall_degree B' fun d k β a ha => by
      obtain ⟨k, rfl⟩ := e.surjective k
      have h j : B' d (Function.update β (e k) (a j)) = B _ := congrArg B (hF d β k (a j))
      simp only [h]
      exact hlim _ _ _ _ (tendsToZeroSmoothly_factorRestriction k (tendsToZeroSmoothly_iff.2 ha))
    refine ⟨γ ∘ₗ (DeRhamForms.pullback (boundaryRetraction z)).toLinearMap, fun q => ?_,
      fun y hy => ?_⟩
    · have := boundaryless_power n (m₁ + m₂)
      have := boundaryless_power n m₁
      have := boundaryless_power n m₂
      exact ((hγ q).comp (FormSpace.continuous_pullbackLinear
        (boundaryRetraction z).contMDiff)).congr fun η => congrArg γ (pullback_of η).symm
    · refine (congrArg γ (pullback_boundaryProduct z y)).trans
        ((hB _ _).trans (congrArg B (funext fun a => ?_)))
      obtain ⟨k, rfl⟩ := e.symm.surjective a
      have h (v : Fin (m₁ + m₂)) (hv : v = k) :
          (⟨factorIndex P (e.symm k) _, factorRestriction (e.symm k) _
            (pullbackForm (factorRetraction z (e.symm v)) _ (fieldForm (y (e.symm v))))⟩ :
              (boundaryFields P).Point) = y (e.symm k) := by
        subst hv
        exact factorRestriction_pullback z (hy _)
      exact h _ (e.apply_symm_apply k)

end BVBFV

end
