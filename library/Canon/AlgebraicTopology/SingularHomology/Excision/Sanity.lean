import Canon.AlgebraicTopology.SingularHomology.Excision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Analysis.Normed.Module.Connected

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Simplicial Set Opposite

local notation "𝕊" n => TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin ((n : ℕ) + 1))) 1)

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The empty family has no small simplices. -/
theorem smallSimplices_of_isEmpty (X : TopCat.{u}) {ι : Type*} [IsEmpty ι] (U : ι → Set X) :
    smallSimplices X U = ⊥ :=
  le_bot_iff.1 fun _ _ hσ ↦ by obtain ⟨j, -⟩ := hσ; exact isEmptyElim j

/-- If some member of the family is all of `X`, then `C^U_*(X) → C_*(X)` is an isomorphism. -/
theorem isIso_smallChainComplexι_of_eq_univ (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (j : ι)
    (hj : U j = univ) : IsIso (smallChainComplexι R X U) := by
  have h : smallSimplices X U = ⊤ := top_le_iff.1 fun _ _ _ ↦ ⟨j, hj ▸ subset_univ _⟩
  suffices ∀ S : (toSSet.obj X).Subcomplex, S = ⊤ →
      IsIso (SSet.chainComplexMap S.ι (ModuleCat.of R R)) from this _ h
  rintro S rfl
  have : IsIso (SSet.Subcomplex.ι (⊤ : (toSSet.obj X).Subcomplex)) := by
    rw [← SSet.Subcomplex.topIso_hom]; infer_instance
  exact Functor.map_isIso _ _

/-- The constant `0`-simplex at `0 ∈ ℝ` is small for the family `{{0}}`, though `{0}` has empty
interior. -/
theorem const_mem_smallSimplices_singleton :
    ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ (0 : ℝ)) ∈
      (smallSimplices (TopCat.of ℝ) ![({0} : Set ℝ)]).obj (op ⦋0⦌) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; simp⟩

/-- `𝟙 ≠ 0` on the coefficient module `R`. -/
theorem id_ne_zero_moduleCat [Nontrivial R] : (𝟙 (ModuleCat.of R R)) ≠ 0 := fun h ↦ by
  have := congrArg (fun φ : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ φ.hom (1 : R)) h
  simp at this

/-- A simplex that is not `U`-small is not in the image of `C^U_m(X) → C_m(X)`. -/
theorem not_epi_smallChainComplexι_f [Nontrivial R] (X : TopCat.{u}) {ι : Type*} (U : ι → Set X)
    {m : ℕ} (σ : (toSSet.obj X) _⦋m⦌) (hσ : σ ∉ (smallSimplices X U).obj _) :
    ¬ Epi ((smallChainComplexι R X U).f m) := by
  intro hepi
  classical
  let g : ((toSSet.obj X).chainComplex (ModuleCat.of R R)).X m ⟶ ModuleCat.of R R :=
    Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) m)
      fun τ ↦ if τ = σ then 𝟙 _ else 0
  have hg (τ) : (toSSet.obj X).ιChainComplex τ ≫ g = if τ = σ then 𝟙 _ else 0 :=
    Cofan.IsColimit.fac _ _ τ
  have h0 : (smallChainComplexι R X U).f m ≫ g = (smallChainComplexι R X U).f m ≫ 0 := by
    refine SSet.chainComplex_hom_ext fun τ ↦ ?_
    rw [smallChainComplexι, SSet.ι_chainComplexMap_f_assoc, hg, if_neg, comp_zero, comp_zero]
    rintro e
    exact hσ (e ▸ τ.2)
  have h1 := hg σ
  rw [(cancel_epi _).1 h0, comp_zero, if_pos rfl] at h1
  exact id_ne_zero_moduleCat R h1.symm

/-- The singular 1-simplex `t ↦ t₀` of `ℝ`, with image `[0, 1]`. -/
def crossingSimplex : (toSSet.obj (TopCat.of ℝ)) _⦋1⦌ :=
  ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌)).symm
    ⟨fun t : stdSimplex ℝ (Fin 2) ↦ (t : Fin 2 → ℝ) 0,
      (continuous_apply 0).comp continuous_subtype_val⟩

/-- For `A = (-∞, 1)` and `B = (0, ∞)` (so `A ∪ B = ℝ`), `C_1(A+B) ≠ C_1(ℝ)`: the simplex with
image `[0, 1]` lies in neither. -/
theorem not_epi_smallChainComplexPair_one :
    ¬ Epi ((smallChainComplexι ℤ (TopCat.of ℝ) _ :
      smallChainComplexPair ℤ (TopCat.of ℝ) (Iio 1) (Ioi 0) ⟶ _).f 1) := by
  refine not_epi_smallChainComplexι_f ℤ _ _ crossingSimplex ?_
  rintro ⟨j, hj⟩
  rw [crossingSimplex, Equiv.apply_symm_apply] at hj
  fin_cases j
  · have := hj ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩, rfl⟩
    simp at this
  · have := hj ⟨⟨Pi.single 1 1, single_mem_stdSimplex ℝ 1⟩, rfl⟩
    simp at this

/-- For `A = X`, `C_*(A+B) → C_*(X)` is an isomorphism. -/
theorem isIso_smallChainComplexPair_univ (X : TopCat.{u}) (B : Set X) :
    IsIso (smallChainComplexι R X _ : smallChainComplexPair R X univ B ⟶ _) :=
  isIso_smallChainComplexι_of_eq_univ R X _ 0 rfl

/-- The lift `C_*(A) ⟶ C_*(A+B)` followed by `C_*(A+B) ⟶ C_*(X)` is the map induced by `A ↪ X`. -/
theorem smallChainComplexPairInl_comp_ι (X : TopCat.{u}) (A B : Set X) :
    smallChainComplexPairInl R X A B ≫
        (smallChainComplexι R X _ : smallChainComplexPair R X A B ⟶ _) =
      SSet.chainComplexMap (toSSet.map (ofHom ⟨Subtype.val, continuous_subtype_val⟩))
        (ModuleCat.of R R) := by
  simp only [smallChainComplexPairInl, smallChainComplexι, SSet.chainComplexMap,
    ← Functor.map_comp]
  rfl

/-- The lift `C_*(B) ⟶ C_*(A+B)` followed by `C_*(A+B) ⟶ C_*(X)` is the map induced by `B ↪ X`. -/
theorem smallChainComplexPairInr_comp_ι (X : TopCat.{u}) (A B : Set X) :
    smallChainComplexPairInr R X A B ≫
        (smallChainComplexι R X _ : smallChainComplexPair R X A B ⟶ _) =
      SSet.chainComplexMap (toSSet.map (ofHom ⟨Subtype.val, continuous_subtype_val⟩))
        (ModuleCat.of R R) := by
  simp only [smallChainComplexPairInr, smallChainComplexι, SSet.chainComplexMap,
    ← Functor.map_comp]
  rfl

/-- `ψ ∘ φ = 0`: `(x, -x) ↦ x - x`. -/
theorem smallChainComplexPairφ_comp_ψ (X : TopCat.{u}) (A B : Set X) :
    smallChainComplexPairφ R X A B ≫ smallChainComplexPairψ R X A B = 0 := by
  rw [smallChainComplexPairφ, smallChainComplexPairψ, biprod.lift_desc, Preadditive.neg_comp,
    ← sub_eq_add_neg, sub_eq_zero]
  simp only [smallChainComplexPairInl, smallChainComplexPairInr, SSet.chainComplexMap,
    ← Functor.map_comp]
  rfl

/-- The identity of `Sⁿ` has degree `1`. -/
theorem isSphereDegree_id (n : ℕ) : IsSphereDegree (𝟙 (𝕊 n)) 1 := by
  rw [IsSphereDegree, CategoryTheory.Functor.map_id, one_smul]

/-- A constant map `Sⁿ → Sⁿ`, `n > 0`, has degree `0`. -/
theorem isSphereDegree_const {n : ℕ} (hn : n ≠ 0) (y : 𝕊 n) :
    IsSphereDegree (ofHom (ContinuousMap.const (𝕊 n) y)) 0 := by
  have hz : IsZero ((singularHomology ℤ n).obj (TopCat.of PUnit.{1})) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat ℤ) n
      (ModuleCat.of ℤ ℤ) (TopCat.of PUnit.{1}) hn
  have e : ofHom (ContinuousMap.const (𝕊 n) y) =
      ofHom (ContinuousMap.const (𝕊 n) PUnit.unit) ≫ ofHom (ContinuousMap.const _ y) := rfl
  rw [IsSphereDegree, e, CategoryTheory.Functor.map_comp, zero_smul]
  exact (congrArg (_ ≫ ·) (hz.eq_of_src _ 0)).trans comp_zero

/-- On `S⁰` the identity has degree `d` exactly when `d = 1` (`H₀(S⁰)` is free and nonzero). -/
theorem isSphereDegree_id_zero_iff (d : ℤ) : IsSphereDegree (𝟙 (𝕊 0)) d ↔ d = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isSphereDegree_id 0⟩
  rw [IsSphereDegree, CategoryTheory.Functor.map_id] at h
  have : Nonempty (𝕊 0) := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let ε : (singularHomology ℤ 0).obj (𝕊 0) ⟶ ModuleCat.of ℤ ℤ :=
    singularHomology₀ε (𝕊 0) (ModuleCat.of ℤ ℤ)
  have hε : ε ≠ 0 := fun h0 ↦ by
    have h1 := singularHomology₀Iso_sigma_desc_id (𝕊 0) (ModuleCat.of ℤ ℤ)
    rw [show singularHomology₀ε (𝕊 0) (ModuleCat.of ℤ ℤ) = 0 from h0, ← Iso.eq_inv_comp,
      comp_zero] at h1
    have h2 := Sigma.ι_desc (fun _ : ZerothHomotopy (𝕊 0) ↦ 𝟙 (ModuleCat.of ℤ ℤ))
      (ZerothHomotopy.mk (Classical.arbitrary _))
    rw [h1, comp_zero] at h2
    exact id_ne_zero_moduleCat ℤ h2.symm
  obtain ⟨x, hx⟩ : ∃ x, ε.hom x ≠ 0 := by
    by_contra! hx
    exact hε (ModuleCat.hom_ext (LinearMap.ext hx))
  have e1 : (d • 𝟙 ((singularHomology ℤ 0).obj (𝕊 0))) ≫ ε = 𝟙 _ ≫ ε := by rw [← h]
  simp only [Preadditive.zsmul_comp, Category.id_comp] at e1
  have e2 := congrArg (fun φ ↦ φ.hom x) e1
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, smul_eq_mul] at e2
  have : (d - 1) * ε.hom x = 0 := by rw [sub_mul, one_mul, e2, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx)

/-- `deg 𝟙 = 1` for the function `sphereDegree`, on `S⁰`. -/
theorem sphereDegree_id_zero : sphereDegree (𝟙 (𝕊 0)) = 1 := by
  have hu : ∃! d, IsSphereDegree (𝟙 (𝕊 0)) d :=
    ⟨1, isSphereDegree_id 0, fun d hd ↦ (isSphereDegree_id_zero_iff d).1 hd⟩
  rw [sphereDegree, dif_pos hu]
  exact (isSphereDegree_id_zero_iff _).1 hu.exists.choose_spec

/-- Local-degree data for the identity at `x`, with `U = V = Sⁿ`. -/
def idLocalDegreeData (n : ℕ) (x : 𝕊 n) : LocalDegreeData (𝟙 (𝕊 n)) x where
  U := univ
  V := univ
  isOpen_U := isOpen_univ
  isOpen_V := isOpen_univ
  mem_U := mem_univ x
  mapsTo := mapsTo_univ _ _
  eq_of_mem _ _ h := h

/-- Induced maps of pairs compose along a triangle commuting on the ambient spaces. -/
theorem singularHomologyMap_comp {P Q S : TopPair.{u}} (g : P ⟶ Q) (h : Q ⟶ S) (k : P ⟶ S)
    (hr : g.hom.right ≫ h.hom.right = k.hom.right)
    (n : ℕ) : TopPair.singularHomologyMap R g n ≫ TopPair.singularHomologyMap R h n =
      TopPair.singularHomologyMap R k n := by
  simp only [TopPair.singularHomologyMap, ← HomologicalComplex.homologyMap_comp]
  congr 1
  apply coequalizer.hom_ext
  simp [← CategoryTheory.Functor.map_comp_assoc, hr]

/-- The identity of `Sⁿ` has local degree `1` at every point. -/
theorem hasLocalDegree_id (n : ℕ) (x : 𝕊 n) : (idLocalDegreeData n x).HasLocalDegree 1 := by
  intro a b hab
  rw [one_smul]
  change _ = (LocalDegreeData.toRel (n := n) x).hom b
  rw [← hab, ← ModuleCat.comp_apply, singularHomologyMap_comp ℤ (idLocalDegreeData n x).restrict
    (idLocalDegreeData n x).inclV (idLocalDegreeData n x).inclU rfl]
  rfl

/-- When the local degree relation has a unique solution `d`, `localDegree` returns that `d`. -/
theorem localDegree_eq_of_existsUnique {n : ℕ} {f : (𝕊 n) ⟶ 𝕊 n} {x : 𝕊 n}
    {D : LocalDegreeData f x} {d : ℤ} (hu : ∃! d, D.HasLocalDegree d)
    (hd : D.HasLocalDegree d) : D.localDegree = d := by
  rw [LocalDegreeData.localDegree, dif_pos hu]
  exact hu.unique hu.exists.choose_spec hd

/-- A constant map `Sⁿ → Sⁿ`, `n > 0`, has no local-degree data: an open `U ∋ x` with
`U ∩ f⁻¹(y) = {x}` would make `{x}` open in the connected space `Sⁿ`. -/
theorem isEmpty_localDegreeData_const (m : ℕ)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    IsEmpty (LocalDegreeData (ofHom (ContinuousMap.const (𝕊 (m + 1)) y)) x) := by
  refine ⟨fun D ↦ ?_⟩
  have hU : D.U = {x} := subset_antisymm (fun x' hx' ↦ D.eq_of_mem x' hx' rfl)
    (singleton_subset_iff.2 D.mem_U)
  have hopen : IsOpen ({x} : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) :=
    hU ▸ D.isOpen_U
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega))
      0 zero_le_one)
  rcases isClopen_iff.1 ⟨isClosed_singleton, hopen⟩ with h | h
  · exact singleton_ne_empty _ h
  · have hmem : (⟨-x.1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
        ∈ ({x} : Set _) := h ▸ mem_univ _
    have h1 : -x.1 = x.1 := congrArg Subtype.val hmem
    have h2 : (2 : ℝ) • x.1 = 0 := by rw [two_smul]; nth_rw 1 [← h1]; exact neg_add_cancel _
    have h3 : x.1 = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h4 := x.2
    rw [h3] at h4
    simp at h4

/-- A point of the plane lies on the unit circle iff `a² + b² = 1`. -/
theorem mem_circle_iff (p : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) :
    p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  have e : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [mem_sphere_zero_iff_norm, ← e]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have h0 := norm_nonneg p
    nlinarith [sq_nonneg (‖p‖ - 1), sq_nonneg (‖p‖ + 1)]

/-- The squaring map of the plane, `(a, b) ↦ (a² - b², 2ab)` (`z ↦ z²` on `ℂ`). -/
def planeSq (p : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1)) :=
  !₂[p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1]

@[simp] theorem planeSq_apply_zero (p : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) :
    planeSq p 0 = p 0 ^ 2 - p 1 ^ 2 := rfl

@[simp] theorem planeSq_apply_one (p : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) :
    planeSq p 1 = 2 * p 0 * p 1 := rfl

/-- Squaring is continuous. -/
theorem continuous_planeSq : Continuous planeSq := by
  unfold planeSq
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> simp <;> fun_prop)

/-- Squaring maps the unit circle to itself. -/
theorem planeSq_mem_circle (p : 𝕊 1) : planeSq p.1 ∈ Metric.sphere 0 1 := by
  rw [mem_circle_iff, planeSq_apply_zero, planeSq_apply_one]
  have h := (mem_circle_iff p.1).1 p.2
  calc (p.1 0 ^ 2 - p.1 1 ^ 2) ^ 2 + (2 * p.1 0 * p.1 1) ^ 2 = (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
        ring
    _ = 1 := by rw [h, one_pow]

/-- The doubling map `S¹ → S¹`, `z ↦ z²`. -/
def circleDoubling : (𝕊 1) ⟶ 𝕊 1 :=
  ofHom ⟨fun p ↦ ⟨planeSq p.1, planeSq_mem_circle p⟩,
    (continuous_planeSq.comp continuous_subtype_val).subtype_mk planeSq_mem_circle⟩

@[simp] theorem circleDoubling_apply (p : 𝕊 1) : (circleDoubling p).1 = planeSq p.1 := rfl

/-- The base point `x = (1, 0)` of the circle. -/
def circleBasePoint : 𝕊 1 := ⟨!₂[1, 0], by rw [mem_circle_iff]; simp⟩

/-- The open right half-circle `{(a, b) ∈ S¹ | a > 0}`. -/
def circleRightHalf : Set (𝕊 1) := {p | 0 < p.1 0}

/-- The right half-circle is open. -/
theorem isOpen_circleRightHalf : IsOpen circleRightHalf :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- On the right half-circle, `x = (1, 0)` is the only point with `z² = 1`. -/
theorem eq_circleBasePoint_of_mem_rightHalf (p : 𝕊 1) (hp : p ∈ circleRightHalf)
    (h : circleDoubling p = circleDoubling circleBasePoint) : p = circleBasePoint := by
  have hp' : 0 < p.1 0 := hp
  have h0 : p.1 0 ^ 2 - p.1 1 ^ 2 = 1 := by
    have := congrArg (fun q : 𝕊 1 ↦ q.1 0) h
    simpa [circleDoubling, circleBasePoint] using this
  have h1 : 2 * p.1 0 * p.1 1 = 0 := by
    have := congrArg (fun q : 𝕊 1 ↦ q.1 1) h
    simpa [circleDoubling, circleBasePoint] using this
  have hb : p.1 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · nlinarith
    · exact h2
  have ha : p.1 0 = 1 := by
    rw [hb] at h0
    nlinarith
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [circleBasePoint] using ha
  · simpa [circleBasePoint] using hb

/-- Local-degree data for the doubling map `z ↦ z²` of `S¹` at `x = (1, 0)`: `U` the open right
half-circle (separating `x` from the other preimage `(-1, 0)` of `f x`), `V = S¹`.
Original citation: Hatcher, Algebraic Topology, p. 135–136.
See more: Møller, From singular chains to Alexander Duality, 1.57 (Local degree) (U a neighbourhood of
one point of a finite fibre, f(`U`) ⊆ V). -/
def doublingLocalDegreeData : LocalDegreeData circleDoubling circleBasePoint where
  U := circleRightHalf
  V := univ
  isOpen_U := isOpen_circleRightHalf
  isOpen_V := isOpen_univ
  mem_U := show (0 : ℝ) < (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))) 0 by simp
  mapsTo := mapsTo_univ _ _
  eq_of_mem := eq_circleBasePoint_of_mem_rightHalf

/-- The other preimage `(-1, 0)` of `f x`: `U = S¹` would not isolate `x`. -/
theorem circleDoubling_neg_basePoint :
    circleDoubling ⟨!₂[-1, 0], by rw [mem_circle_iff]; simp⟩ = circleDoubling circleBasePoint := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circleDoubling, circleBasePoint]

end TopCat
