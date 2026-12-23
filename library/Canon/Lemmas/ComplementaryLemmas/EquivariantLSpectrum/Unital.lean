import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Precomposition
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Smash
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.UnitFamily
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.UniverseSum
import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace

/-!
# Foldings and twist isometries
-/

open CategoryTheory CoordinateFree OnePoint Topology
open FoundationalLemmas.Hopkins (summand)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The inclusion of the second summand, as a pair. -/
def ThomPoint.second (V : Submodule ℝ U) : ThomPoint V (sumSubspace (⊥ : Submodule ℝ U) V) where
  isometry := ⟨summand 1⟩
  vector := 0
  map_mem x hx := ⟨(Submodule.mem_bot ℝ).2 rfl, by
    change Pi.single (M := fun _ : Fin 2 => U) 1 x 1 ∈ V
    rwa [Pi.single_eq_same]⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

section Twist

omit [InnerProductSpace ℝ U] in
theorem norm_sq_sum (x : PiLp 2 fun _ : Fin 2 => U) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

omit [InnerProductSpace ℝ U] in
theorem norm_sq_toLp (a b : U) :
    ‖(toLp 2 ![a, b] : PiLp 2 fun _ : Fin 2 => U)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
  norm_sq_sum _

omit [InnerProductSpace ℝ U] in
theorem toLp_add (a b a' b' : U) : (toLp 2 ![a + a', b + b'] : PiLp 2 fun _ : Fin 2 => U) =
    toLp 2 ![a, b] + toLp 2 ![a', b'] :=
  PiLp.ext fun i => by fin_cases i <;> rfl

theorem toLp_smul (c : ℝ) (a b : U) : (toLp 2 ![c • a, c • b] : PiLp 2 fun _ : Fin 2 => U) =
    c • toLp 2 ![a, b] :=
  PiLp.ext fun i => by fin_cases i <;> rfl

omit [InnerProductSpace ℝ U] in
theorem toLp_zero : (toLp 2 ![0, 0] : PiLp 2 fun _ : Fin 2 => U) = 0 :=
  PiLp.ext fun i => by fin_cases i <;> rfl

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] in
theorem toLp_self (x : PiLp 2 fun _ : Fin 2 => U) : toLp 2 ![x 0, x 1] = x :=
  PiLp.ext fun i => by fin_cases i <;> rfl

variable (e : PiLp 2 (fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U)

/-- The isometry `(a, e(b, v)) ↦ (τ(a, b), v)` of `U ⊕ U`. -/
def twistIsometry (τ : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    PiLp 2 (fun _ : Fin 2 => U) →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun x := toLp 2 ![τ (toLp 2 ![x 0, e.symm (x 1) 0]), e.symm (x 1) 1]
  map_add' x y := by
    rw [← toLp_add]
    have h : e.symm ((x + y) 1) = e.symm (x 1) + e.symm (y 1) := map_add e.symm (x 1) (y 1)
    rw [h]
    exact congrArg (fun z => toLp 2 ![z, _]) ((congrArg τ (toLp_add (x 0) (e.symm (x 1) 0) (y 0)
      (e.symm (y 1) 0))).trans (map_add τ.toLinearIsometry _ _))
  map_smul' c x := by
    have h : e.symm ((c • x) 1) = c • e.symm (x 1) := map_smul e.symm c (x 1)
    rw [h]
    exact (congrArg (fun z => toLp 2 ![z, _])
      ((congrArg τ (toLp_smul c (x 0) (e.symm (x 1) 0))).trans
        (map_smul τ.toLinearIsometry c _))).trans (toLp_smul c _ _)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h₁ : ‖τ (toLp 2 ![x 0, e.symm (x 1) 0])‖ ^ 2 = ‖x 0‖ ^ 2 + ‖e.symm (x 1) 0‖ ^ 2 :=
      (congrArg (· ^ 2) (τ.toLinearIsometry.norm_map _)).trans (norm_sq_toLp _ _)
    have h₂ : ‖x 1‖ ^ 2 = ‖e.symm (x 1) 0‖ ^ 2 + ‖e.symm (x 1) 1‖ ^ 2 :=
      (congrArg (· ^ 2) (e.symm.norm_map (x 1)).symm).trans (norm_sq_sum _)
    refine (norm_sq_toLp _ _).trans ?_
    rw [norm_sq_sum x, h₁, h₂, add_assoc]

/-- The isometry `(e(a, b), v) ↦ (a, τ(b, v))` of `U ⊕ U`. -/
def twistIsometry' (τ : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    PiLp 2 (fun _ : Fin 2 => U) →ₗᵢ[ℝ] PiLp 2 fun _ : Fin 2 => U where
  toFun x := toLp 2 ![e.symm (x 0) 0, τ (toLp 2 ![e.symm (x 0) 1, x 1])]
  map_add' x y := by
    rw [← toLp_add]
    have h : e.symm ((x + y) 0) = e.symm (x 0) + e.symm (y 0) := map_add e.symm (x 0) (y 0)
    rw [h]
    exact congrArg (fun z => toLp 2 ![_, z]) ((congrArg τ (toLp_add (e.symm (x 0) 1) (x 1)
      (e.symm (y 0) 1) (y 1))).trans (map_add τ.toLinearIsometry _ _))
  map_smul' c x := by
    have h : e.symm ((c • x) 0) = c • e.symm (x 0) := map_smul e.symm c (x 0)
    rw [h]
    exact (congrArg (fun z => toLp 2 ![_, z])
      ((congrArg τ (toLp_smul c (e.symm (x 0) 1) (x 1))).trans
        (map_smul τ.toLinearIsometry c _))).trans (toLp_smul c _ _)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h₁ : ‖τ (toLp 2 ![e.symm (x 0) 1, x 1])‖ ^ 2 = ‖e.symm (x 0) 1‖ ^ 2 + ‖x 1‖ ^ 2 :=
      (congrArg (· ^ 2) (τ.toLinearIsometry.norm_map _)).trans (norm_sq_toLp _ _)
    have h₂ : ‖x 0‖ ^ 2 = ‖e.symm (x 0) 0‖ ^ 2 + ‖e.symm (x 0) 1‖ ^ 2 :=
      (congrArg (· ^ 2) (e.symm.norm_map (x 0)).symm).trans (norm_sq_sum _)
    refine (norm_sq_toLp _ _).trans ?_
    rw [norm_sq_sum x, h₁, h₂, add_assoc]

end Twist

/-- An equivariant isometric isomorphism `U ⊕ U ≅ U`. -/
structure Folding (𝒰 : GUniverse G U) where
  /-- The isomorphism. -/
  equiv : PiLp 2 (fun _ : Fin 2 => U) ≃ₗᵢ[ℝ] U
  equivariant : ∀ (g : G) (x : PiLp 2 fun _ : Fin 2 => U),
    equiv (toLp 2 fun i => 𝒰.act g (x i)) = 𝒰.act g (equiv x)

namespace Folding

variable (e : Folding 𝒰)

/-- The indexing space `e(0 ⊕ V)`. -/
def level (V : 𝒰.indexingSet) : 𝒰.indexingSet :=
  ⟨(sumSubspace (⊥ : Submodule ℝ U) V.1).map e.equiv.toLinearEquiv.toLinearMap,
    have := finiteDimensional_sumSubspace (⊥ : Submodule ℝ U) V.1
    inferInstance, by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨toLp 2 fun i => 𝒰.act g (x i), ⟨?_, V.2.2 g _ hx.2⟩, e.equivariant g x⟩
      have : x 0 = 0 := (Submodule.mem_bot ℝ).1 hx.1
      exact (Submodule.mem_bot ℝ).2 ((congrArg (𝒰.act g) this).trans (map_zero _))⟩

/-- The isomorphism `e : 0 ⊕ V ≅ e(0 ⊕ V)` as a pair. -/
def fold (V : 𝒰.indexingSet) : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V.1) (e.level V).1 where
  isometry := ⟨e.equiv.toLinearIsometry⟩
  vector := 0
  map_mem x hx := ⟨x, hx, rfl⟩
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- The inverse of the isomorphism `e : 0 ⊕ V ≅ e(0 ⊕ V)` as a pair. -/
def unfold (V : 𝒰.indexingSet) :
    ThomPoint (e.level V).1 (sumSubspace (⊥ : Submodule ℝ U) V.1) where
  isometry := ⟨e.equiv.symm.toLinearIsometry⟩
  vector := 0
  map_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e.equiv.symm_apply_apply x).symm ▸ hx
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- The isometry `(a, e(b, v)) ↦ (τ(a, b), v)` as a pair. -/
def twist (τ : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) (V : 𝒰.indexingSet) :
    ThomPoint (sumSubspace (⊥ : Submodule ℝ U) (e.level V).1)
      (sumSubspace (⊥ : Submodule ℝ U) V.1) where
  isometry := ⟨twistIsometry e.equiv τ⟩
  vector := 0
  map_mem x hx := by
    obtain ⟨y, hy, hy'⟩ := hx.2
    have h₀ : x 0 = 0 := (Submodule.mem_bot ℝ).1 hx.1
    have h₁ : y 0 = 0 := (Submodule.mem_bot ℝ).1 hy.1
    have h : e.equiv.symm (x 1) = y := (congrArg e.equiv.symm hy'.symm).trans
      (e.equiv.symm_apply_apply y)
    refine ⟨(Submodule.mem_bot ℝ).2 ?_, ?_⟩
    · change τ (toLp 2 ![x 0, e.equiv.symm (x 1) 0]) = 0
      rw [h, h₀, h₁, toLp_zero]
      exact map_zero τ.toLinearIsometry
    · change e.equiv.symm (x 1) 1 ∈ V.1
      rw [h]
      exact hy.2
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

/-- A linear isometry of `U` as a pair from `0` to `0`. -/
def zeroPair (n : LinearIsometrySpace U U) :
    ThomPoint (⊥ : Submodule ℝ U) (⊥ : Submodule ℝ U) where
  isometry := n
  vector := 0
  map_mem x hx := by
    rw [(Submodule.mem_bot ℝ).1 hx]
    exact (map_zero n.toLinearIsometry).symm ▸ zero_mem _
  vector_mem := zero_mem _
  inner_eq_zero _ _ := inner_zero_right _

theorem comp_id {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {V : Submodule ℝ E} {W : Submodule ℝ F} (p : ThomPoint V W) :
    p.comp (.id V) = p :=
  ThomPoint.ext (fun _ => rfl)
    ((congrArg (· + p.vector) (map_zero p.isometry.toLinearIsometry)).trans (zero_add _))

theorem unfold_comp_fold (V : 𝒰.indexingSet) : (e.unfold V).comp (e.fold V) = .id _ :=
  ThomPoint.ext (fun x => e.equiv.symm_apply_apply x)
    ((add_zero _).trans (map_zero e.equiv.symm))

theorem twist_apply (τ : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) (V : 𝒰.indexingSet)
    (x : PiLp 2 fun _ : Fin 2 => U) {y : PiLp 2 fun _ : Fin 2 => U} (hy : e.equiv.symm (x 1) = y) :
    (e.twist τ V).isometry x = toLp 2 ![τ (toLp 2 ![x 0, y 0]), y 1] := by
  subst hy
  rfl

/-- The isomorphism `e` as an isometry `U ⊕ U → U`. -/
def isometry : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U := ⟨e.equiv.toLinearIsometry⟩

/-- The isometry `c ↦ e(0, c)` of `U`. -/
def shift : LinearIsometrySpace U U := ⟨e.equiv.toLinearIsometry.comp (summand 1)⟩

theorem symm_shift (c : U) : e.equiv.symm (e.shift c) = toLp 2 ![0, c] :=
  (e.equiv.symm_apply_apply _).trans (PiLp.ext fun i => by fin_cases i <;> rfl)

/-- The isometry `(e(a, b), v) ↦ (a, h(b, v))` as a pair. -/
def untwist {V V' : 𝒰.indexingSet} (h : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V.1) V'.1) :
    ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V.1) (sumSubspace (⊥ : Submodule ℝ U) V'.1) where
  isometry := ⟨twistIsometry' e.equiv h.isometry⟩
  vector := toLp 2 ![0, h.vector]
  map_mem x hx := by
    have h₀ : x 0 = 0 := (Submodule.mem_bot ℝ).1 hx.1
    have hs : e.equiv.symm (x 0) = 0 := (congrArg e.equiv.symm h₀).trans (map_zero _)
    refine ⟨(Submodule.mem_bot ℝ).2 (congrArg (fun y => y 0) hs), ?_⟩
    change h.isometry (toLp 2 ![e.equiv.symm (x 0) 1, x 1]) ∈ V'.1
    rw [hs]
    exact h.map_mem _ ⟨(Submodule.mem_bot ℝ).2 rfl, hx.2⟩
  vector_mem := ⟨zero_mem _, h.vector_mem⟩
  inner_eq_zero x hx := by
    have h₀ : x 0 = 0 := (Submodule.mem_bot ℝ).1 hx.1
    have hs : e.equiv.symm (x 0) = 0 := (congrArg e.equiv.symm h₀).trans (map_zero _)
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change inner ℝ (e.equiv.symm (x 0) 0) (0 : U) +
      inner ℝ (h.isometry (toLp 2 ![e.equiv.symm (x 0) 1, x 1])) h.vector = 0
    rw [inner_zero_right, zero_add, hs]
    exact h.inner_eq_zero _ ⟨(Submodule.mem_bot ℝ).2 rfl, hx.2⟩

theorem untwist_apply {V V' : 𝒰.indexingSet}
    (h : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V.1) V'.1) (x : PiLp 2 fun _ : Fin 2 => U)
    {y : PiLp 2 fun _ : Fin 2 => U} (hy : e.equiv.symm (x 0) = y) :
    (e.untwist h).isometry x = toLp 2 ![y 0, h.isometry (toLp 2 ![y 1, x 1])] := by
  subst hy
  rfl

theorem second_comp {V V' : 𝒰.indexingSet}
    (h : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V.1) V'.1)
    (τ : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    (ThomPoint.second V'.1).comp (h.comp (e.twist τ V)) = (e.untwist h).comp
      (e.twist ⟨e.shift.toLinearIsometry.comp τ.toLinearIsometry⟩ V) := by
  refine ThomPoint.ext (fun x => ?_) ?_
  · refine Eq.trans ?_
      (e.untwist_apply h _ (e.symm_shift (τ (toLp 2 ![x 0, e.equiv.symm (x 1) 0])))).symm
    refine PiLp.ext fun i => ?_
    fin_cases i <;> rfl
  · refine (add_zero _).trans (Eq.symm ?_)
    refine (congrArg (· + toLp 2 ![0, h.vector])
      (map_zero (e.untwist h).isometry.toLinearIsometry)).trans ((zero_add _).trans ?_)
    have hv : h.isometry 0 + h.vector = h.vector :=
      (congrArg (· + h.vector) (map_zero h.isometry.toLinearIsometry)).trans (zero_add _)
    refine PiLp.ext fun i => ?_
    fin_cases i
    · rfl
    · exact hv.symm

end Folding

/-- A pair `(f, w)` on `V` with `f(V') ⊆ W`, for `V ⊆ V'`, is a pair on `V'` after a translation. -/
theorem ThomPoint.exists_comp_translation {E F : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V V' : Submodule ℝ E} {W : Submodule ℝ F} [FiniteDimensional ℝ V'] (h : V ≤ V')
    (p : ThomPoint V W) (hp : ∀ v ∈ V', p.isometry v ∈ W) :
    ∃ (p' : ThomPoint V' W) (a : ↥(V' ⊓ Vᗮ)), p'.comp (.translation h a) = p := by
  let A : Submodule ℝ F := V'.map p.isometry.toLinearIsometry.toLinearMap
  obtain ⟨_, ⟨a, ha, rfl⟩, w, hw, hpw⟩ := A.exists_add_mem_mem_orthogonal p.vector
  have hw' (v) (hv : v ∈ V') : inner ℝ (p.isometry v) w = 0 := hw _ ⟨v, hv, rfl⟩
  have hsub : w = p.vector - p.isometry a := by
    rw [hpw]
    exact (add_sub_cancel_left _ _).symm
  have ha' : a ∈ Vᗮ := fun v hv => by
    have h₁ : inner ℝ (p.isometry v) p.vector = 0 := p.inner_eq_zero v hv
    rw [hpw, inner_add_right, hw' v (h hv), add_zero] at h₁
    exact (p.isometry.toLinearIsometry.inner_map_map v a).symm.trans h₁
  refine ⟨⟨p.isometry, w, hp, ?_, hw'⟩, ⟨a, ha, ha'⟩, ThomPoint.ext (fun _ => rfl) hpw.symm⟩
  rw [hsub]
  exact sub_mem p.vector_mem (hp a ha)

theorem sumSubspace_bot_mono {V V' : Submodule ℝ U} (h : V ≤ V') :
    sumSubspace (⊥ : Submodule ℝ U) V ≤ sumSubspace ⊥ V' := fun _ hx => ⟨hx.1, h hx.2⟩

end ComplementaryLemmas
