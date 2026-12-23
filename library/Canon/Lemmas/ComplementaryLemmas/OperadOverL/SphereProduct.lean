import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SpherePower

/-!
# The products of the sphere spectrum

A linear isometry `ξ : Uⁿ → E` gives a product of `n` points of the sphere spectrum over `U` with
values in the sphere spectrum over `E`. On vectors it is `ξ`. As vectors generate the sphere
spectrum, no other function that is based in each variable and compatible with the structure maps
is.

## Main definitions

* `ComplementaryLemmas.Sphere.mul`: the product.

## Main statements

* `ComplementaryLemmas.Sphere.span_sphere`: vectors generate the sphere spectrum.
* `ComplementaryLemmas.Sphere.isMulti_mul`, `ComplementaryLemmas.Sphere.mul_point`: the properties of the product.
-/

universe u

open CoordinateFree
open ComplementaryLemmas.FunctionSpectrum (mem_piLevel)
open ComplementaryLemmas.LevelPoint (IsMulti IsShift Span spanSpectrum)
open CoordinateFree.IndexingSet (mapIsometry piLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels spherePrespectrum)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.Sphere

variable {U E : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {n : ℕ}

section Span

variable (U) in
/-- The points of the sphere spectrum that vectors give. -/
def IsVector (p : LevelPoint (sphere U).obj) : Prop := ∃ v, p = ⟨p.1, point p.1 v⟩

/-- Vectors generate the sphere spectrum. -/
theorem span_sphere (p : LevelPoint (sphere U).obj) : Span (IsVector U) p := by
  let η := (spherePrespectrum (allLevels U)).toSpectrification
  have hη (V : allLevels U) (v : OnePoint V.1) : Span (IsVector U) ⟨V, η.map V v⟩ := by
    induction v using OnePoint.rec with
    | infty => exact (congrArg (fun y => Span (IsVector U) ⟨V, y⟩) (η.map_base V)).mpr (.base V)
    | coe v => exact .of ⟨v, rfl⟩
  let g : spherePrespectrum (allLevels U) ⟶ (spanSpectrum (IsVector U)).obj :=
    { map := fun V => ⟨fun v => ⟨_, hη V v⟩, (η.map V).continuous.subtype_mk _⟩
      map_base := fun V => Subtype.ext (η.map_base V)
      map_structureMap := fun V W h p => Subtype.ext (η.map_structureMap V W h p) }
  refine LevelPoint.span_of_section (f := Prespectrum.descend g) (hom_ext fun V v => ?_) p
  exact congrArg (fun f : spherePrespectrum (allLevels U) ⟶ (spanSpectrum (IsVector U)).obj =>
    (f.map V (OnePoint.some v)).1) (Prespectrum.toSpectrification_descend g)

/-- Functions of several points of the sphere spectrum are determined by their values on vectors. -/
theorem eq_of_point {ξ : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E} {Z : Spectrum.{u, u} (allLevels E)}
    {F G : (Fin n → LevelPoint (sphere U).obj) → LevelPoint Z.obj} (hF : IsMulti ξ F)
    (hG : IsMulti ξ G) (h : ∀ (V : Fin n → allLevels U) (v : ∀ j, (V j).1),
      F (fun j => ⟨V j, point (V j) (v j)⟩) = G fun j => ⟨V j, point (V j) (v j)⟩) : F = G := by
  refine funext fun p => hF.eq_of_span hG (B := fun _ => IsVector U) (fun p hp => ?_)
    fun i => span_sphere (p i)
  choose v hv using hp
  rw [funext hv]
  exact h _ v

end Span

/-- The inclusion of a summand of `Uⁿ`. -/
def summand (j : Fin n) : U →ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => U :=
  ⟨(WithLp.linearEquiv 2 ℝ (Fin n → U)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : Fin n => U) j, PiLp.norm_single 2 (fun _ : Fin n => U) j⟩

theorem summand_same (j : Fin n) (a : U) : summand j a j = a :=
  PiLp.single_eq_same (β := fun _ : Fin n => U) 2 j a

theorem summand_of_ne {j k : Fin n} (h : k ≠ j) (a : U) : summand j a k = 0 :=
  PiLp.single_eq_of_ne (β := fun _ : Fin n => U) 2 h a

theorem inner_summand (j k : Fin n) (h : j ≠ k) (a b : U) :
    inner ℝ (summand j a) (summand k b) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain rfl | hl := eq_or_ne l j
  · rw [summand_of_ne h, inner_zero_right]
  · rw [summand_of_ne hl, inner_zero_left]

theorem sum_summand (a : Fin n → U) :
    ((List.finRange n).map fun j => summand j (a j)).sum = toLp 2 a := by
  rw [← Fin.sum_univ_def]
  refine PiLp.ext fun k => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · exact summand_same k (a k)
  · exact fun j _ h => summand_of_ne h.symm (a j)
  · simp

/-- The zero subspace. -/
abbrev zeroLevel : allLevels E :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ E))⟩

theorem orthogonal_zeroLevel (x : E) : x ∈ (zeroLevel (E := E)).1ᗮ := by simp

/-- The unit of the sphere spectrum, as a point of its pullback along an isometry. -/
def unitPoint (ξ : U →ₗᵢ[ℝ] E) : LevelPoint ((Spectrum.pullback ξ).obj (sphere E)).obj :=
  ⟨zeroLevel, point (mapIsometry ξ zeroLevel) 0⟩

variable (ξ : PiLp 2 (fun _ : Fin n => U) →ₗᵢ[ℝ] E)

/-- The product of `n` points of the sphere spectrum along a linear isometry `Uⁿ → E`. -/
def mul (x : Fin n → LevelPoint (sphere U).obj) : LevelPoint (sphere E).obj :=
  LevelPoint.push ξ (power summand x (List.finRange n) (unitPoint ξ))

theorem level_power (x : Fin n → LevelPoint (sphere U).obj)
    {Z : Spectrum.{u, u} (allLevels (PiLp 2 fun _ : Fin n => U))} (z : Z.obj.space zeroLevel) :
    (power summand x (List.finRange n) (⟨zeroLevel, z⟩ : LevelPoint Z.obj)).1 =
      piLevel fun j => (x j).1 := by
  refine Subtype.ext ((power_level inner_summand x (List.nodup_finRange n)
    fun _ _ _ => orthogonal_zeroLevel _).trans ?_)
  rw [bot_sup_eq]
  refine le_antisymm (iSup₂_le fun j _ => ?_) fun c hc => ?_
  · rintro _ ⟨a, ha, rfl⟩
    refine mem_piLevel.2 fun k => ?_
    change summand j a k ∈ _
    obtain rfl | h := eq_or_ne k j
    · rwa [summand_same]
    · rw [summand_of_ne h]
      exact zero_mem _
  · rw [show c = toLp 2 fun j => c j from rfl, ← sum_summand, ← Fin.sum_univ_def]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (List.mem_finRange j)
        (Submodule.mem_map_of_mem (mem_piLevel.1 hc j)))

/-- The product is based in each variable and compatible with the structure maps. -/
theorem isMulti_mul : IsMulti ξ (mul ξ) where
  level x := congrArg (mapIsometry ξ) (level_power x _)
  base x j hj := power_base (p := unitPoint ξ) inner_summand x (List.nodup_finRange n)
    (fun _ _ _ => orthogonal_zeroLevel _) (.inr ⟨j, List.mem_finRange j, hj⟩)
  shift x a x' h := by
    have := power_shift (p := unitPoint ξ) inner_summand (List.nodup_finRange n)
      (fun _ _ _ => orthogonal_zeroLevel _) (fun _ _ _ => orthogonal_zeroLevel _)
      (IsShift.refl (unitPoint ξ)) h
    rw [zero_add, sum_summand] at this
    exact IsShift.push ξ this

/-- On vectors the product is the isometry. -/
theorem mul_point (V : Fin n → allLevels U) (v : ∀ j, (V j).1) :
    mul ξ (fun j => ⟨V j, point (V j) (v j)⟩) = ⟨mapIsometry ξ (piLevel V),
      point _ ⟨ξ (toLp 2 fun j => (v j : U)),
        Submodule.mem_map_of_mem (mem_piLevel.2 fun j => (v j).2)⟩⟩ := by
  have := power_point inner_summand V v (List.nodup_finRange n) (p := unitPoint ξ)
    fun _ _ _ => orthogonal_zeroLevel _
  rw [sum_summand] at this
  refine (IsShift.push ξ this).eq (r := ⟨_, point _ _⟩) ⟨Submodule.map_mono bot_le,
    ⟨Submodule.mem_map_of_mem (mem_piLevel.2 fun j => (v j).2), ?_⟩, ?_⟩ ((isMulti_mul ξ).level _)
  · rintro _ ⟨b, hb, rfl⟩
    rw [(Submodule.mem_bot ℝ).1 hb]
    simp
  · exact (structureMap_point _ _ _).trans (congrArg (point _) (Subtype.ext (zero_add _)))

/-- The product is the only function that is based in each variable, compatible with the structure
maps and on vectors the isometry. -/
theorem eq_mul {F : (Fin n → LevelPoint (sphere U).obj) → LevelPoint (sphere E).obj}
    (hF : IsMulti ξ F) (h : ∀ (V : Fin n → allLevels U) (v : ∀ j, (V j).1),
      ∃ (W : allLevels E) (w : W.1), F (fun j => ⟨V j, point (V j) (v j)⟩) = ⟨W, point W w⟩ ∧
        (w : E) = ξ (toLp 2 fun j => (v j : U))) : F = mul ξ :=
  eq_of_point hF (isMulti_mul ξ) fun V v => by
    obtain ⟨W, w, e, hw⟩ := h V v
    obtain rfl : W = mapIsometry ξ (piLevel V) :=
      (congrArg Sigma.fst e).symm.trans (hF.level _)
    rw [mul_point, e]
    exact congrArg (fun w => Sigma.mk _ (point _ w)) (Subtype.ext hw)

end ComplementaryLemmas.Sphere
