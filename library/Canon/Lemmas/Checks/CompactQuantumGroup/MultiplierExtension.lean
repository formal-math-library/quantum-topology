/-
The extension of id ⊗ φ to the multiplier algebras.
-/
import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.QuantumGroup.Woronowicz.Corepresentation
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

/-!
# Unitary corepresentations as an equation between multipliers

A homomorphism `ψ : X → Y` of C*-algebras for which the products `ψ x * y` span a dense subspace of
`Y` extends to the multiplier algebras in exactly one way.  For a unital `φ : A → B` this applies to
`id ⊗ φ : K(H) ⊗ A → K(H) ⊗ B`.  So a unitary multiplier `v` of `K(H) ⊗ A` is a corepresentation of
`(A, Δ)` exactly when `(id ⊗ Δ) v = v₁₂ v₁₃` in the multiplier algebra of `K(H) ⊗ (A ⊗ A)`.

## Main definitions and results

* `Checks.MultiplierExtension.existsUnique_extension`: the extension of one multiplier.
* `Checks.MultiplierExtension.extend`: the `*`-homomorphism of multiplier algebras of `id ⊗ φ`.
* `Checks.MultiplierExtension.exists_starAlgHom_isMultiplierExtension_iff`: it is the only one that
  sends every `k ⊗ a` to `k ⊗ φ(a)`.
* `Checks.MultiplierExtension.isUnitaryCorepresentation_iff`: the equation.
-/

noncomputable section

open CStarMinTensor CompactMatrixQuantumGroup Filter InnerProductSpace MultiplierAlgebra Topology
open scoped CStarAlgebra

universe u

namespace Checks.MultiplierExtension

/-- Operators of bounded norm that converge on a set with dense span converge everywhere, and the
limit is a continuous operator. -/
theorem exists_forall_tendsto {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {l : Filter α} [l.NeBot] {T : α → E →L[ℂ] E} {C : ℝ}
    (hT : ∀ᶠ a in l, ‖T a‖ ≤ C) {s : Set E} (hs : Dense (Submodule.span ℂ s : Set E))
    (h : ∀ x ∈ s, ∃ z, Tendsto (fun a => T a x) l (𝓝 z)) :
    ∃ f : E →L[ℂ] E, ∀ x, Tendsto (fun a => T a x) l (𝓝 (f x)) := by
  have hC : 0 ≤ C := by
    obtain ⟨a, ha⟩ := hT.exists
    exact (norm_nonneg _).trans ha
  let D : Submodule ℂ E :=
    { carrier := {x | ∃ z, Tendsto (fun a => T a x) l (𝓝 z)}
      add_mem' := fun ⟨z, hz⟩ ⟨w, hw⟩ => ⟨z + w, by simpa only [map_add] using hz.add hw⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c _ ⟨z, hz⟩ => ⟨c • z, by simpa only [map_smul] using hz.const_smul c⟩ }
  have hD : Dense (D : Set E) := hs.mono (Submodule.span_le.2 h)
  have hlim : ∀ x, ∃ z, Tendsto (fun a => T a x) l (𝓝 z) := fun x => by
    rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := hD.exists_dist_lt x (div_pos hε (by positivity : 0 < 4 * (C + 1)))
    refine ⟨Metric.ball z (ε / 2), mem_map.2 ?_, fun u hu v hv => ?_⟩
    · filter_upwards [hT, hz.eventually (Metric.ball_mem_nhds z (by positivity : 0 < ε / 4))]
        with a ha hza
      have h1 : ‖T a (x - y)‖ ≤ C * (ε / (4 * (C + 1))) :=
        ((T a).le_of_opNorm_le ha _).trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact hy.le) hC)
      have h2 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : ‖T a y - z‖ < ε / 4 := by rwa [← dist_eq_norm]
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
        show T a x - z = T a (x - y) + (T a y - z) by rw [map_sub]; abel]
      linarith [norm_add_le (T a (x - y)) (T a y - z)]
    · rw [Metric.mem_ball] at hu hv
      linarith [dist_triangle_right u v z]
  choose f hf using hlim
  refine ⟨LinearMap.mkContinuous
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y)) (by
        simpa only [map_add] using (hf x).add (hf y))
      map_smul' := fun c x => tendsto_nhds_unique (hf (c • x)) (by
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul c) } C fun x => ?_, hf⟩
  exact le_of_tendsto (hf x).norm (hT.mono fun a ha => (T a).le_of_opNorm_le ha x)

section General

variable {X Y : Type u} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y] (ψ : X →⋆ₙₐ[ℂ] Y)
  (hψ : Dense (Submodule.span ℂ {z | ∃ x y, z = ψ x * y} : Set Y))

include hψ in
/-- The left action of the extension. -/
theorem exists_left (m : 𝓜(ℂ, X)) :
    ∃ f : Y →L[ℂ] Y, ∀ x y, f (ψ x * y) = ψ (m.fst x) * y := by
  let _ := CStarAlgebra.spectralOrder X
  have := CStarAlgebra.spectralOrderedRing X
  have hl := CStarAlgebra.increasingApproximateUnit X
  have hlim : ∀ x y, Tendsto (fun e => ContinuousLinearMap.mul ℂ Y (ψ (m.fst e)) (ψ x * y))
      (CStarAlgebra.approximateUnit X) (𝓝 (ψ (m.fst x) * y)) := fun x y => by
    have h := ((((map_continuous ψ).comp m.fst.continuous).tendsto x).comp
      (hl.tendsto_mul_right x)).mul_const y
    refine h.congr fun e => ?_
    simp [m.fst_mul_right, mul_assoc]
  have hbound : ∀ᶠ e in CStarAlgebra.approximateUnit X,
      ‖ContinuousLinearMap.mul ℂ Y (ψ (m.fst e))‖ ≤ ‖m‖ := by
    filter_upwards [hl.eventually_norm] with e he
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℂ Y _).trans
      ((NonUnitalStarAlgHom.norm_apply_le ψ _).trans ((m.fst.le_opNorm e).trans ?_))
    rw [m.norm_fst]
    exact mul_le_of_le_one_right (norm_nonneg _) he
  obtain ⟨f, hf⟩ := exists_forall_tendsto hbound hψ fun _ ⟨x, y, h⟩ => ⟨_, h ▸ hlim x y⟩
  exact ⟨f, fun x y => tendsto_nhds_unique (hf _) (hlim x y)⟩

include hψ in
/-- A multiplier of `X` extends to `Y` in exactly one way. -/
theorem existsUnique_extension (m : 𝓜(ℂ, X)) :
    ∃! m' : 𝓜(ℂ, Y), ∀ x, m'.fst (ψ x) = ψ (m.fst x) ∧ m'.snd (ψ x) = ψ (m.snd x) := by
  obtain ⟨f, hf⟩ := exists_left ψ hψ m
  obtain ⟨g, hg⟩ := exists_left ψ hψ (star m)
  -- the products `ψ x * y` suffice for equations of continuous linear maps
  have hext : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Y →L[ℂ] E},
      (∀ x y, S (ψ x * y) = T (ψ x * y)) → S = T := fun h =>
    ContinuousLinearMap.ext_on hψ fun _ ⟨x, y, hz⟩ => hz ▸ h x y
  have hstar : ∀ b y, ψ (star b) * g y = star (ψ (m.fst b)) * y := fun b => by
    refine DFunLike.congr_fun (hext (S := (ContinuousLinearMap.mul ℂ Y (ψ (star b))).comp g)
      (T := ContinuousLinearMap.mul ℂ Y (star (ψ (m.fst b)))) fun x y => ?_)
    have h : star b * (star m).fst x = star (m.fst b) * x := by
      rw [DoubleCentralizer.star_fst, ← star_mul, m.central, star_mul, star_star]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hg]
    rw [← mul_assoc, ← map_mul, h, map_mul, map_star, mul_assoc]
  let m' : 𝓜(ℂ, Y) :=
    { fst := f
      snd := (((starₗᵢ ℂ : Y ≃ₗᵢ⋆[ℂ] Y) : Y →L⋆[ℂ] Y).comp g).comp
        ((starₗᵢ ℂ : Y ≃ₗᵢ⋆[ℂ] Y) : Y →L⋆[ℂ] Y)
      central := fun x => by
        refine DFunLike.congr_fun (hext (S := ContinuousLinearMap.mul ℂ Y (star (g (star x))))
          (T := (ContinuousLinearMap.mul ℂ Y x).comp f) fun b y => ?_)
        have h := congrArg star (hstar b (star x))
        simp only [star_mul, star_star, map_star] at h
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hf]
        rw [← mul_assoc, h, mul_assoc] }
  have hfst : ∀ x, m'.fst (ψ x) = ψ (m.fst x) := fun x =>
    DoubleCentralizer.eq_of_forall_mul_eq' fun y => by
      rw [← m'.fst_mul_right]
      exact hf x y
  refine ⟨m', fun x => ⟨hfst x, DoubleCentralizer.eq_of_forall_mul_eq' ?_⟩, fun w hw =>
    DoubleCentralizer.ext_fst (DFunLike.congr_fun (hext fun x y => ?_))⟩
  · refine DFunLike.congr_fun (hext (S := ContinuousLinearMap.mul ℂ Y (m'.snd (ψ x)))
      (T := ContinuousLinearMap.mul ℂ Y (ψ (m.snd x))) fun b y => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    rw [m'.central, m'.fst_mul_right, hfst, ← mul_assoc, ← map_mul, ← m.central, map_mul, mul_assoc]
  · rw [w.fst_mul_right, m'.fst_mul_right, (hw x).1, hfst]

/-- The extension of `ψ` to the multiplier algebras. -/
def extension : 𝓜(ℂ, X) →⋆ₐ[ℂ] 𝓜(ℂ, Y) :=
  have h := existsUnique_extension ψ hψ
  have hc : ∀ m x, (h m).choose.fst (ψ x) = ψ (m.fst x) ∧ (h m).choose.snd (ψ x) = ψ (m.snd x) :=
    fun m => (h m).choose_spec.1
  have hu : ∀ m m', (∀ x, m'.fst (ψ x) = ψ (m.fst x) ∧ m'.snd (ψ x) = ψ (m.snd x)) →
      (h m).choose = m' := fun m m' hm => ((h m).choose_spec.2 m' hm).symm
  { toFun := fun m => (h m).choose
    map_one' := hu _ _ fun x => by simp
    map_mul' := fun m n => hu _ _ fun x => by simp [hc]
    map_zero' := hu _ _ fun x => by simp
    map_add' := fun m n => hu _ _ fun x => by simp [hc]
    commutes' := fun c => hu _ _ fun x => by simp [Algebra.algebraMap_eq_smul_one]
    map_star' := fun m => hu _ _ fun x => by simp [hc, ← map_star] }

/-- A `*`-homomorphism of the multiplier algebras that is `ψ` on `X` extends every multiplier. -/
theorem isExtension_of_coe {Ψ : 𝓜(ℂ, X) →⋆ₐ[ℂ] 𝓜(ℂ, Y)} (h : ∀ x : X, Ψ x = (ψ x : Y))
    (m : 𝓜(ℂ, X)) (x : X) :
    (Ψ m).fst (ψ x) = ψ (m.fst x) ∧ (Ψ m).snd (ψ x) = ψ (m.snd x) := by
  have hl : Ψ m * (ψ x : Y) = (ψ (m.fst x) : Y) := by
    rw [← h, ← h, ← map_mul]
    exact congrArg Ψ (DoubleCentralizer.ext_fst fun z => m.fst_mul_right x z)
  have hr : ((ψ x : Y) : 𝓜(ℂ, Y)) * Ψ m = (ψ (m.snd x) : Y) := by
    rw [← h, ← h, ← map_mul]
    exact congrArg Ψ (DoubleCentralizer.ext_fst fun z => (m.central x z).symm)
  refine ⟨DoubleCentralizer.eq_of_forall_mul_eq' fun z => ?_,
    DoubleCentralizer.eq_of_forall_mul_eq' fun z => ?_⟩
  · exact ((Ψ m).fst_mul_right _ z).symm.trans (congrArg (fun n : 𝓜(ℂ, Y) => n.fst z) hl)
  · exact ((Ψ m).central _ z).trans (congrArg (fun n : 𝓜(ℂ, Y) => n.fst z) hr)

end General

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (H) in
/-- The homomorphism `id ⊗ φ` from `K(H) ⊗ A` to `K(H) ⊗ B`. -/
def mapCompactHom (φ : A →⋆ₐ[ℂ] B) : compactTensor H A →⋆ₙₐ[ℂ] compactTensor H B where
  toFun := mapCompact φ
  map_smul' _ _ := Subtype.ext (map_smul (mapRight (H →L[ℂ] H) φ) _ _)
  map_zero' := Subtype.ext (map_zero (mapRight (H →L[ℂ] H) φ))
  map_add' _ _ := Subtype.ext (map_add (mapRight (H →L[ℂ] H) φ) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (mapRight (H →L[ℂ] H) φ) _ _)
  map_star' _ := Subtype.ext (map_star (mapRight (H →L[ℂ] H) φ) _)

/-- The products with the image of `id ⊗ φ` span a dense subspace of `K(H) ⊗ B`. -/
theorem dense_span_mapCompactHom (φ : A →⋆ₐ[ℂ] B) :
    Dense (Submodule.span ℂ {z | ∃ x y, z = mapCompactHom H φ x * y} :
      Set (compactTensor H B)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  set D := (Submodule.span ℂ {z | ∃ x y, z = mapCompactHom H φ x * y}).topologicalClosure
  have : IsClosed (D : Set (compactTensor H B)) := Submodule.isClosed_topologicalClosure _
  have h0 : D.mkQL = 0 := compactTensor_clm_ext fun x y b => by
    refine (Submodule.Quotient.mk_eq_zero D).2 (Submodule.le_topologicalClosure _ ?_)
    rcases subsingleton_or_nontrivial H with hH | hH
    · rw [show rankOneTmul x y b = 0 from Subtype.ext (by
        rw [QuantumCorep.coe_rankOneTmul, Subsingleton.elim x 0]; simp [tmul])]
      exact zero_mem _
    obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    refine Submodule.subset_span ⟨rankOneTmul x e 1, rankOneTmul e y b, ?_⟩
    rw [QuantumCorep.rankOneTmul_eq_mul he]
    congr 1
    exact Subtype.ext ((mapRight_tmul _ φ _ _).trans (by rw [map_one]; rfl)).symm
  exact (Submodule.eq_top_iff').2 fun z =>
    (Submodule.Quotient.mk_eq_zero D).1 (DFunLike.congr_fun h0 z)

variable (H) in
/-- The extension of `id ⊗ φ` to the multiplier algebras. -/
def extend (φ : A →⋆ₐ[ℂ] B) : 𝓜(ℂ, compactTensor H A) →⋆ₐ[ℂ] 𝓜(ℂ, compactTensor H B) :=
  extension (mapCompactHom H φ) (dense_span_mapCompactHom φ)

/-- The multiplier `(id ⊗ φ) m` is the only one that extends `m`. -/
theorem isMultiplierExtension_iff {φ : A →⋆ₐ[ℂ] B} {m : 𝓜(ℂ, compactTensor H A)}
    {m' : 𝓜(ℂ, compactTensor H B)} : IsMultiplierExtension φ m m' ↔ m' = extend H φ m := by
  have h := (existsUnique_extension (mapCompactHom H φ) (dense_span_mapCompactHom φ) m).choose_spec
  exact ⟨h.2 m', fun hm => hm ▸ h.1⟩

/-- **The extension of `id ⊗ φ` to the multipliers.**  There is exactly one `*`-homomorphism from
the multiplier algebra of `K(H) ⊗ A` to that of `K(H) ⊗ B` which sends every `|x⟩⟨y| ⊗ a` to
`|x⟩⟨y| ⊗ φ(a)`, and `IsMultiplierExtension φ m m'` says that it sends `m` to `m'`. -/
theorem exists_starAlgHom_isMultiplierExtension_iff (φ : A →⋆ₐ[ℂ] B) :
    ∃ Φ : 𝓜(ℂ, compactTensor H A) →⋆ₐ[ℂ] 𝓜(ℂ, compactTensor H B),
      (∀ m m', IsMultiplierExtension φ m m' ↔ Φ m = m') ∧
      ∀ Ψ : 𝓜(ℂ, compactTensor H A) →⋆ₐ[ℂ] 𝓜(ℂ, compactTensor H B),
        (∀ (x y : H) (a : A), Ψ (rankOneTmul x y a) = rankOneTmul x y (φ a)) ↔ Ψ = Φ := by
  refine ⟨extend H φ, fun m m' => isMultiplierExtension_iff.trans eq_comm,
    fun Ψ => ⟨fun h => ?_, ?_⟩⟩
  · have hcoe (x : compactTensor H A) : Ψ x = (mapCompactHom H φ x : compactTensor H B) := by
      let S : compactTensor H A →⋆ₙₐ[ℂ] 𝓜(ℂ, compactTensor H B) :=
        (Ψ : 𝓜(ℂ, compactTensor H A) →⋆ₙₐ[ℂ] _).comp (DoubleCentralizer.coeHom (𝕜 := ℂ))
      let T : compactTensor H A →⋆ₙₐ[ℂ] 𝓜(ℂ, compactTensor H B) :=
        (DoubleCentralizer.coeHom (𝕜 := ℂ)).comp (mapCompactHom H φ)
      let S' : compactTensor H A →L[ℂ] 𝓜(ℂ, compactTensor H B) :=
        { (S : compactTensor H A →ₗ[ℂ] 𝓜(ℂ, compactTensor H B)) with cont := map_continuous S }
      let T' : compactTensor H A →L[ℂ] 𝓜(ℂ, compactTensor H B) :=
        { (T : compactTensor H A →ₗ[ℂ] 𝓜(ℂ, compactTensor H B)) with cont := map_continuous T }
      refine DFunLike.congr_fun (compactTensor_clm_ext (S := S') (T := T') fun x y a => ?_) x
      exact (h x y a).trans (congrArg _ (Subtype.ext (mapRight_tmul _ φ _ a).symm))
    ext1 m
    exact isMultiplierExtension_iff.1 fun x => isExtension_of_coe _ hcoe m x
  · rintro rfl x y a
    have e : rankOneTmul x y (φ a) = mapCompactHom H φ (rankOneTmul x y a) :=
      Subtype.ext (mapRight_tmul _ φ _ a).symm
    rw [e]
    exact (isMultiplierExtension_iff.1 fun z =>
      ⟨(map_mul (mapCompactHom H φ) _ z).symm, (map_mul (mapCompactHom H φ) z _).symm⟩).symm

/-- **Unitary corepresentations.**  A unitary multiplier `v` of `K(H) ⊗ A` is a corepresentation of
`(A, Δ)` exactly when `(id ⊗ Δ) v = v₁₂ v₁₃`. -/
theorem isUnitaryCorepresentation_iff {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {v : 𝓜(ℂ, compactTensor H A)} :
    IsUnitaryCorepresentation Δ v ↔ v ∈ unitary (𝓜(ℂ, compactTensor H A)) ∧
      extend H Δ v = extend H (CStarMinTensor.inl A A) v * extend H (CStarMinTensor.inr A A) v := by
  simp only [IsUnitaryCorepresentation, isMultiplierExtension_iff]
  exact and_congr_right fun _ => ⟨fun ⟨_, _, h, h', h''⟩ => by rw [← h'', h, h'],
    fun h => ⟨_, _, rfl, rfl, h.symm⟩⟩

end Checks.MultiplierExtension
