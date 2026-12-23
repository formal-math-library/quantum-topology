import Canon.AlgebraicTopology.Bordism.FramedSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Instances.Sphere

open Bundle Manifold Set
open scoped ContDiff

local notation "𝔼" m:max => EuclideanSpace ℝ (Fin m)

noncomputable section

namespace StablyFramedSingularManifold

section Plumbing

variable {B : Type*} [TopologicalSpace B] [IsEmpty B]
variable {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]
variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)]

/-- A vector bundle whose base is empty is framed, in the only possible way. -/
def emptyFraming :
    Bundle.Framing ℝ F E :=
  haveI : IsEmpty (TotalSpace F E) := ⟨fun z => isEmptyElim z.proj⟩
  Bundle.Framing.ofHomeomorph Homeomorph.empty (fun z => isEmptyElim z.proj)
    (fun y => isEmptyElim y)

/-- A bundle over an empty base has just one stable framing, namely the class represented by
`emptyFraming` at level `0`. -/
theorem stableFraming_eq_of_isEmpty
    (ξ : Bundle.StableFraming F E) : ξ = Quot.mk _ ⟨0, Quotient.mk _ emptyFraming⟩ := by
  -- Stabilising once replaces any representative by the empty framing one level higher.
  have up : ∀ (n : ℕ) (S : Bundle.Framing ℝ (F × (Fin n → ℝ)) (E ×ᵇ Trivial B (Fin n → ℝ))),
      (Quot.mk _ ⟨n, Quotient.mk _ S⟩ : Bundle.StableFraming F E) =
        Quot.mk _ ⟨n + 1, Quotient.mk _ emptyFraming⟩ := by
    intro n S
    exact Quot.sound ⟨n, S, emptyFraming, fun y => isEmptyElim y, rfl, rfl⟩
  -- Hence the empty framings of all levels represent one class.
  have down (n : ℕ) : (Quot.mk _ ⟨n, Quotient.mk _ emptyFraming⟩ : Bundle.StableFraming F E)
      = Quot.mk _ ⟨0, Quotient.mk _ emptyFraming⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => exact (up n emptyFraming).symm.trans ih
  obtain ⟨⟨n, c⟩, rfl⟩ := Quot.exists_rep ξ
  obtain ⟨S, rfl⟩ := Quotient.exists_rep c
  exact (up n S).trans (down (n + 1))

end Plumbing

section Plumbing

variable {X : Type*} [TopologicalSpace X]
variable {k : ℕ}

/-- When two closed singular `k`-manifolds over `X` are both empty, the empty manifold `W = ∅` is
a bordism from one to the other. -/
def emptyBordism (M₀ M₁ : SingularManifold.{0} X ∞ (𝓡 k))
    [IsEmpty M₀.M] [IsEmpty M₁.M] : SingularManifold.Bordism M₀ M₁ :=
  letI : ChartedSpace
      (ModelProd (𝔼 k) (EuclideanHalfSpace 1)) PEmpty := ChartedSpace.empty _ _
  { W := PEmpty
    F := fun y => isEmptyElim y, continuous_F := continuous_of_discreteTopology
    incl := fun y => isEmptyElim y
    isSmoothEmbedding_incl :=
      ⟨⟨PUnit, inferInstance, inferInstance, fun y => isEmptyElim y⟩, .of_subsingleton _⟩
    range_incl := by
      ext y
      exact isEmptyElim y
    F_comp_incl := by
      funext y
      exact isEmptyElim y }

instance : Subsingleton (𝔼 0) := ⟨fun _ _ => PiLp.ext fun j => j.elim0⟩

/-- The one-point manifold `ℝ⁰`, framed at level `0` by `Tℝ⁰ ≅ ℝ⁰ × ℝ⁰`. -/
def pointFraming :
    Bundle.Framing ℝ (𝔼 0 × (Fin 0 → ℝ)) ((TangentSpace (𝓡 0) : 𝔼 0 → Type _) ×ᵇ
      Trivial (𝔼 0) (Fin 0 → ℝ)) :=
  Bundle.Framing.ofHomeomorph
    { toFun := fun _ => 0
      invFun _ := ⟨0, ((0 : 𝔼 0), (0 : Fin 0 → ℝ))⟩
      left_inv := by
        rintro ⟨y, u⟩
        obtain rfl := Subsingleton.elim (0 : 𝔼 0) y
        obtain rfl : ((0 : 𝔼 0), (0 : Fin 0 → ℝ)) = u := Subsingleton.elim
          (α := 𝔼 0 × (Fin 0 → ℝ)) _ _
        rfl
      right_inv _ := Subsingleton.elim _ _
      continuous_toFun := continuous_const, continuous_invFun := continuous_const }
    (fun _ => Subsingleton.elim _ _) fun _ =>
      ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

end Plumbing

section Plumbing

instance : Fact ((0 : ℝ) < 1) where
  out := one_pos

lemma fderivWithin_Icc_affine (s : Icc (0 : ℝ) 1) (b m : ℝ) (g : ℝ → 𝔼 1)
    (hg : EqOn g (fun x => (b + m * x) • EuclideanSpace.single 0 1) (Icc 0 1)) :
    WithLp.ofLp (fderivWithin ℝ g (Icc 0 1) s 1) 0 = m := by
  have haff : HasFDerivWithinAt
      (fun x : ℝ => (b + m * x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      ((m • (1 : ℝ →L[ℝ] ℝ)).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))
      (Icc 0 1) s :=
    ((((hasFDerivAt_id (s : ℝ)).const_smul m).const_add b).smul_const _).hasFDerivWithinAt
  have hder := (haff.congr (fun x hx => hg hx) (hg s.2)).fderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s s.2)
  rw [hder]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, one_apply_eq_self,
    PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, Fin.isValue]

lemma one_Icc_coord (s : Icc (0 : ℝ) 1) :
    WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0 = if (s : ℝ) < 1 then 1 else -1 := by
  have hdiff := (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1) s.1
    s.2).mdifferentiableWithinAt one_ne_zero
  change WithLp.ofLp (oneTangentSpaceIcc s) 0 = _
  rw [oneTangentSpaceIcc_def, hdiff.mfderivWithin]
  simp only [projIcc_val, mfld_simps]
  split_ifs with hlt
  · -- below the top end the chart is `x ↦ x`
    rw [Icc_chartedSpaceChartAt_of_le_top hlt]
    refine fderivWithin_Icc_affine s 0 1 _ fun x hx => ?_
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [projIcc_of_mem _ hx, modelWithCornersEuclideanHalfSpace, ModelWithCorners.mk_coe,
      IccLeftChart_apply, Function.comp_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, id_eq, Fin.isValue, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, sub_zero, zero_add, one_mul, mul_one]
  · -- at the top end the chart is `x ↦ 1 - x`
    rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hlt)]
    refine fderivWithin_Icc_affine s 1 (-1) _ fun x hx => ?_
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [projIcc_of_mem _ hx, sub_eq_add_neg, modelWithCornersEuclideanHalfSpace,
      ModelWithCorners.mk_coe, IccRightChart_apply, Function.comp_apply, chartAt_self_eq,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, Fin.isValue,
      PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, neg_mul, one_mul, mul_one]

/-- The coordinate, in the preferred chart at `s ∈ [0, 1]`, of the unit tangent vector `1` that
Mathlib puts there; it is a sign. -/
def sgnIcc (s : Icc (0 : ℝ) 1) : ℝ :=
  WithLp.ofLp (1 : TangentSpace (𝓡∂ 1) s) 0

lemma sgnIcc_sq (s : Icc (0 : ℝ) 1) : sgnIcc s * sgnIcc s = 1 := by
  have hval : sgnIcc s = if (s : ℝ) < 1 then 1 else -1 := one_Icc_coord s
  rw [hval]
  split_ifs <;> norm_num

lemma sgnIcc_bot :
    sgnIcc (⊥ : Icc (0 : ℝ) 1) = 1 := by
  rw [sgnIcc, one_Icc_coord]
  exact if_pos (show ((⊥ : Icc (0:ℝ) 1) : ℝ) < 1 from zero_lt_one)

lemma sgnIcc_top :
    sgnIcc (⊤ : Icc (0 : ℝ) 1) = -1 := by
  rw [sgnIcc, one_Icc_coord]
  exact if_neg (show ¬((⊤ : Icc (0:ℝ) 1) : ℝ) < 1 from lt_irrefl 1)

lemma one_Icc_eq (s : Icc (0 : ℝ) 1) :
    (1 : TangentSpace (𝓡∂ 1) s) = sgnIcc s • EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change sgnIcc s = sgnIcc s * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  rw [PiLp.single_eq_same, mul_one]

lemma eq_smul_one_Icc (s : Icc (0 : ℝ) 1) (u : 𝔼 1) :
    u = (sgnIcc s * WithLp.ofLp u 0) • (1 : TangentSpace (𝓡∂ 1) s) := by
  refine PiLp.ext fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change _ = (sgnIcc s * WithLp.ofLp u 0) * sgnIcc s
  rw [mul_right_comm, sgnIcc_sq, one_mul]

/-- The image of `u ∈ T_s` under the differential of the inclusion `Subtype.val : [0, 1] → ℝ`. -/
def dval (s : Icc (0 : ℝ) 1) (u : 𝔼 1) : ℝ :=
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s u

lemma dval_eq (s : Icc (0 : ℝ) 1) (u : 𝔼 1) : dval s u = sgnIcc s * WithLp.ofLp u 0 := by
  unfold dval
  conv_lhs =>
    rw [eq_smul_one_Icc s u, map_smul, mfderiv_subtypeVal_Icc_one]
  exact mul_one _

lemma sgnIcc_smul_eq (s : Icc (0 : ℝ) 1) (u : 𝔼 1) :
    sgnIcc s • u = dval s u • EuclideanSpace.single (0 : Fin 1) 1 := by
  refine PiLp.ext fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [PiLp.smul_apply, PiLp.smul_apply, PiLp.single_eq_same, dval_eq, smul_eq_mul, smul_eq_mul,
    mul_one]

lemma tangentMapWithin_projIcc_eq (s : Icc (0 : ℝ) 1) (u : 𝔼 1) :
    tangentMapWithin 𝓘(ℝ) (𝓡∂ 1)
      (projIcc 0 1 zero_le_one) (Icc 0 1)
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((s : ℝ), WithLp.ofLp u 0)) =
      (⟨s, sgnIcc s • u⟩ : TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)) := by
  refine Bundle.TotalSpace.ext (projIcc_val zero_le_one s) (heq_of_eq ?_)
  change mfderivWithin 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) (Icc 0 1) (s : ℝ)
    (WithLp.ofLp u 0 : TangentSpace 𝓘(ℝ) (s : ℝ)) = _
  -- write the vector as a multiple of the unit vector and use linearity
  rw [show (WithLp.ofLp u 0 : TangentSpace 𝓘(ℝ) (s : ℝ)) =
    WithLp.ofLp u 0 • (1 : TangentSpace 𝓘(ℝ) (s : ℝ)) from (mul_one _).symm, map_smul]
  erw [mfderivWithin_projIcc_one s.2, one_Icc_eq, projIcc_val]
  refine PiLp.ext fun j => ?_
  obtain rfl : j = 0 := Subsingleton.elim j 0
  change WithLp.ofLp u 0 * (sgnIcc s * WithLp.ofLp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) =
    sgnIcc s * WithLp.ofLp u 0
  rw [PiLp.single_eq_same]
  ring

end Plumbing

section Cylinder

variable {k a : ℕ} {V : Type*}
  [TopologicalSpace V] [ChartedSpace (𝔼 k) V] [IsManifold (𝓡 k) ∞ V]

variable (V k a) in
/-- The stabilised tangent bundle `T(V × [0, 1]) ⊕ εᵃ` of the cylinder, as a total space. -/
abbrev CylTot : Type _ :=
  TotalSpace ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) ((TangentSpace ((𝓡 k).prod (𝓡∂ 1)) :
    V × Icc (0 : ℝ) 1 → Type _) ×ᵇ Trivial (V × Icc (0 : ℝ) 1) (Fin a → ℝ))

variable (V k a) in
/-- The stabilised tangent bundle `TV ⊕ εᵃ` of an end, as a total space. -/
abbrev EndTot : Type _ :=
  TotalSpace (𝔼 k × (Fin a → ℝ)) ((TangentSpace (𝓡 k) : V → Type _) ×ᵇ
    Trivial V (Fin a → ℝ))

variable (Γ : Bundle.Framing ℝ
  (𝔼 k × (Fin a → ℝ)) ((TangentSpace (𝓡 k) : V → Type _) ×ᵇ Trivial V (Fin a → ℝ)))

/-- Forget the interval direction: `⟨(q, t), ((u, v), w)⟩` is sent to `⟨q, (u, w)⟩`. -/
def cylRestr (z : CylTot k a V) : EndTot k a V :=
  ⟨z.proj.1, ((show 𝔼 k from z.2.1.1), z.2.2)⟩

def cylFwd (z : CylTot k a V) :
    (V × Icc (0 : ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) :=
  (z.proj, (((Γ.toTrivialization (cylRestr z)).2.1,
    sgnIcc z.proj.2 • (show 𝔼 1 from z.2.1.2)), (Γ.toTrivialization (cylRestr z)).2.2))

def cylBwd (y : (V × Icc (0 : ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ))) :
    CylTot k a V :=
  ⟨y.1, (((Γ.toTrivialization.symm y.1.1 (y.2.1.1, y.2.2)).1, sgnIcc y.1.2 • y.2.1.2),
    (Γ.toTrivialization.symm y.1.1 (y.2.1.1, y.2.2)).2)⟩

lemma cylBwd_cylFwd (z : CylTot k a V) : cylBwd Γ (cylFwd Γ z) = z := by
  have hinv := Γ.toTrivialization.symm_apply_apply_mk (Γ.baseSet_eq_univ ▸ mem_univ z.proj.1)
    ((show 𝔼 k from z.2.1.1), z.2.2)
  have htan := congrArg Prod.fst hinv
  have htriv := congrArg Prod.snd hinv
  refine Bundle.TotalSpace.ext rfl <| heq_of_eq <|
    Prod.ext (Prod.ext (α := 𝔼 k) (β := 𝔼 1) ?_ ?_) ?_
  · exact htan
  · change sgnIcc z.proj.2 • sgnIcc z.proj.2 • (show 𝔼 1 from z.2.1.2) = z.2.1.2
    rw [smul_smul, sgnIcc_sq z.proj.2, one_smul]
  · exact htriv

lemma cylFwd_cylBwd (y : (V × Icc (0 : ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ))) :
    cylFwd Γ (cylBwd Γ y) = y := by
  have hinv := Γ.toTrivialization.apply_mk_symm (Γ.baseSet_eq_univ ▸ mem_univ y.1.1)
    (y.2.1.1, y.2.2)
  refine Prod.ext rfl <| Prod.ext (Prod.ext (α := 𝔼 k) (β := 𝔼 1) ?_ ?_) ?_
  · exact congrArg (fun z => z.2.1) hinv
  · change sgnIcc y.1.2 • sgnIcc y.1.2 • y.2.1.2 = y.2.1.2
    rw [smul_smul, sgnIcc_sq y.1.2, one_smul]
  · exact congrArg (fun z => z.2.2) hinv

lemma continuous_cylDiag :
    Continuous fun z : CylTot k a V =>
      ((⟨z.proj, z.2.1⟩ : TangentBundle ((𝓡 k).prod (𝓡∂ 1)) (V × Icc (0 : ℝ) 1)),
        (⟨z.proj, z.2.2⟩ : TotalSpace (Fin a → ℝ)
          (Trivial (V × Icc (0 : ℝ) 1) (Fin a → ℝ)))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (𝔼 k × 𝔼 1) (TangentSpace ((𝓡 k).prod (𝓡∂ 1)) : V × Icc (0 : ℝ) 1 → Type _)
    (Fin a → ℝ) (Trivial (V × Icc (0 : ℝ) 1) (Fin a → ℝ))
  exact hdiag.continuous

lemma continuous_endDiag :
    Continuous fun z : EndTot k a V =>
      ((⟨z.proj, z.2.1⟩ : TangentBundle (𝓡 k) V),
        (⟨z.proj, z.2.2⟩ : TotalSpace (Fin a → ℝ) (Trivial V (Fin a → ℝ)))) := by
  have hdiag := FiberBundle.Prod.isInducing_diag
    (𝔼 k) (TangentSpace (𝓡 k) : V → Type _) (Fin a → ℝ) (Trivial V (Fin a → ℝ))
  exact hdiag.continuous

lemma continuous_cylTriv :
    Continuous fun z : CylTot k a V => (z.2.2 : Fin a → ℝ) :=
  (_root_.continuous_snd.comp <| (Trivial.homeomorphProd _ _).continuous.comp <|
    _root_.continuous_snd.comp continuous_cylDiag).congr fun _ => rfl

lemma continuous_cylTan :
    Continuous fun z : CylTot k a V =>
      (⟨z.proj, z.2.1⟩ : TangentBundle ((𝓡 k).prod (𝓡∂ 1)) (V × Icc (0 : ℝ) 1)) :=
  continuous_fst.comp (continuous_cylDiag (k := k) (a := a) (V := V))

lemma continuous_cylProj :
    Continuous fun z : CylTot k a V => z.proj :=
  (FiberBundle.continuous_proj (𝔼 k × 𝔼 1) (TangentSpace ((𝓡 k).prod (𝓡∂ 1)) :
    V × Icc (0 : ℝ) 1 → Type _)).comp continuous_cylTan

lemma continuous_cylRestr :
    Continuous (cylRestr (k := k) (a := a) (V := V)) := by
  have hsplit : Continuous (equivTangentBundleProd (𝓡 k) V (𝓡∂ 1) (Icc (0:ℝ) 1)) := by
    exact (contMDiff_equivTangentBundleProd (n := 0)).continuous
  have hdiag := FiberBundle.Prod.isInducing_diag
    (𝔼 k) (TangentSpace (𝓡 k) : V → Type _) (Fin a → ℝ) (Trivial V (Fin a → ℝ))
  refine hdiag.continuous_iff.2 (Continuous.prodMk ?_ ?_)
  · exact continuous_fst.comp (hsplit.comp continuous_cylTan)
  · exact (Trivial.homeomorphProd V (Fin a → ℝ)).symm.continuous.comp <|
      (continuous_fst.comp continuous_cylProj).prodMk continuous_cylTriv

lemma continuous_cylFwd :
    Continuous (cylFwd Γ) := by
  have hbase : Continuous fun z : CylTot k a V => z.proj := continuous_cylProj
  have hsplit : Continuous (equivTangentBundleProd (𝓡 k) V (𝓡∂ 1) (Icc (0:ℝ) 1)) := by
    exact (contMDiff_equivTangentBundleProd (n := 0)).continuous
  -- `dval` is the fibre part of the tangent map of the inclusion `[0, 1] → ℝ`
  have hdval : Continuous fun z : TangentBundle (𝓡∂ 1) (Icc (0:ℝ) 1) => dval z.1 z.2 :=
    continuous_snd.comp <| (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp <|
      contMDiff_subtypeVal_Icc.continuous_tangentMap (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hline : Continuous fun z : CylTot k a V => sgnIcc z.proj.2 • (show 𝔼 1 from z.2.1.2) :=
    ((hdval.comp (continuous_snd.comp (hsplit.comp continuous_cylTan))).smul
      continuous_const).congr fun z => (sgnIcc_smul_eq z.proj.2 z.2.1.2).symm
  have hframe := Γ.continuous_toTrivialization.comp continuous_cylRestr
  exact hbase.prodMk (((continuous_fst.comp (continuous_snd.comp hframe)).prodMk hline).prodMk
    (continuous_snd.comp (continuous_snd.comp hframe)))

lemma continuous_cylBwd :
    Continuous (cylBwd Γ) := by
  -- apply the inverse of `Γ` to the coordinates along `V`
  have hframe : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
      (⟨y.1.1, Γ.toTrivialization.symm y.1.1 (y.2.1.1, y.2.2)⟩ : EndTot k a V) := by
    have hinv := Γ.toTrivialization.continuousOn_symm
    rw [Γ.baseSet_eq_univ, univ_prod_univ] at hinv
    have hvec : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
        (y.2.1.1, y.2.2) :=
      (continuous_fst.comp <| continuous_fst.comp continuous_snd).prodMk <|
        continuous_snd.comp continuous_snd
    exact (continuousOn_univ.mp hinv).comp ((continuous_fst.comp continuous_fst).prodMk hvec)
  -- the part of the result tangent to `V`
  have htan : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
      (⟨y.1.1, (Γ.toTrivialization.symm y.1.1 (y.2.1.1, y.2.2)).1⟩ : TangentBundle (𝓡 k) V) :=
    continuous_fst.comp (continuous_endDiag.comp hframe)
  -- the part of the result in `εᵃ`
  have htriv : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
      (Γ.toTrivialization.symm y.1.1 (y.2.1.1, y.2.2)).2 :=
    (_root_.continuous_snd.comp <| (Trivial.homeomorphProd V (Fin a → ℝ)).continuous.comp <|
      _root_.continuous_snd.comp <| continuous_endDiag.comp hframe).congr fun _ => rfl
  -- the tangent map of `projIcc` takes care of the interval direction
  have hline : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((y.1.2 : ℝ), WithLp.ofLp y.2.1.2 0) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp <| (continuous_subtype_val.comp
      (continuous_snd.comp continuous_fst)).prodMk <| (PiLp.continuous_apply 2 _ 0).comp <|
        continuous_snd.comp <| continuous_fst.comp continuous_snd
  have hproj :=
    (contMDiffOn_projIcc (x := (0:ℝ)) (y := 1) (n := 1)).continuousOn_tangentMapWithin le_rfl
      (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn
  have hint : Continuous fun y : (V × Icc (0:ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) =>
      (⟨y.1.2, sgnIcc y.1.2 • y.2.1.2⟩ : TangentBundle (𝓡∂ 1) (Icc (0:ℝ) 1)) :=
    (hproj.comp_continuous hline fun y => y.1.2.2).congr
      fun y => tangentMapWithin_projIcc_eq _ _
  have hglue : Continuous (equivTangentBundleProd (𝓡 k) V (𝓡∂ 1) (Icc (0:ℝ) 1)).symm := by
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have hdiag := FiberBundle.Prod.isInducing_diag
    (𝔼 k × 𝔼 1) (TangentSpace ((𝓡 k).prod (𝓡∂ 1)) : V × Icc (0 : ℝ) 1 → Type _)
    (Fin a → ℝ) (Trivial (V × Icc (0 : ℝ) 1) (Fin a → ℝ))
  refine hdiag.continuous_iff.2 (Continuous.prodMk ?_ ?_)
  · exact (hglue.comp (htan.prodMk hint)).congr fun y => rfl
  · exact ((Trivial.homeomorphProd _ _).symm.continuous.comp
      (continuous_fst.prodMk htriv)).congr fun y => rfl

/-- The homeomorphism from the total space of `T(V × [0, 1]) ⊕ εᵃ` to
`(V × [0, 1]) × ((ℝᵏ × ℝ¹) × ℝᵃ)` that underlies the product framing. -/
def cylHomeomorph :
    CylTot k a V ≃ₜ
      (V × Icc (0 : ℝ) 1) × ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) :=
  { toFun := cylFwd Γ, invFun := cylBwd Γ
    left_inv := cylBwd_cylFwd Γ, right_inv := cylFwd_cylBwd Γ
    continuous_toFun := continuous_cylFwd Γ, continuous_invFun := continuous_cylBwd Γ }

/-- The product framing of `T(V × [0, 1]) ⊕ εᵃ` induced by a framing `Γ` of `TV ⊕ εᵃ`. On the
summand `TV ⊕ εᵃ` it is `Γ`, and on the summand `T[0, 1]` it sends `d/dt` to `e₀`. -/
def cylFraming :
    Bundle.Framing ℝ ((𝔼 k × 𝔼 1) × (Fin a → ℝ)) ((TangentSpace ((𝓡 k).prod (𝓡∂ 1)) :
      V × Icc (0 : ℝ) 1 → Type _) ×ᵇ Trivial (V × Icc (0 : ℝ) 1) (Fin a → ℝ)) :=
  Bundle.Framing.ofHomeomorph (cylHomeomorph Γ) (fun _ => rfl) fun y =>
    have hΓ := Γ.isLinear.linear y.1 (Γ.baseSet_eq_univ ▸ mem_univ y.1)
    { map_add := fun m n => Prod.ext (Prod.ext
        (congrArg (fun e => e.1) (hΓ.map_add ((show 𝔼 k from m.1.1), m.2) (n.1.1, n.2)))
        (smul_add (sgnIcc y.2) _ _))
        (congrArg (fun e => e.2) (hΓ.map_add ((show 𝔼 k from m.1.1), m.2) (n.1.1, n.2)))
      map_smul := fun c m => Prod.ext (Prod.ext
        (congrArg (fun e => e.1) (hΓ.map_smul c ((show 𝔼 k from m.1.1), m.2)))
        (smul_comm (sgnIcc y.2) c _))
        (congrArg (fun e => e.2) (hΓ.map_smul c ((show 𝔼 k from m.1.1), m.2))) }

/-- Both ends of the cylinder at once, as a map `V ⊔ V → V × [0, 1]`: the first copy of `V` is
included as `V × {0}` and the second as `V × {1}`. -/
def endIncl : V ⊕ V → V × Icc (0:ℝ) 1 := Sum.elim (fun v ↦ (v, ⊥)) (fun v ↦ (v, ⊤))

lemma continuous_endIncl : Continuous (endIncl (V := V)) := by
  have hbot : Continuous fun v : V => (v, (⊥ : Icc (0:ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  have htop : Continuous fun v : V => (v, (⊤ : Icc (0:ℝ) 1)) :=
    continuous_id.prodMk continuous_const
  exact hbot.sumElim htop

omit [TopologicalSpace V] in
lemma endIncl_injective :
    Function.Injective (endIncl (V := V)) := by
  have hne : (⊥ : Icc (0:ℝ) 1) ≠ ⊤ := fun e => zero_ne_one (congrArg Subtype.val e)
  rintro (v | v) (w | w) e <;> obtain ⟨hfst, hsnd⟩ := Prod.ext_iff.1 e
  · exact congrArg Sum.inl hfst
  · exact (hne hsnd).elim
  · exact (hne hsnd.symm).elim
  · exact congrArg Sum.inr hfst

lemma isImmersionAt_endIncl (e : V ⊕ V) :
    IsImmersionAtOfComplement (𝔼 1) (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) ∞
      (endIncl (V := V)) e := by
  have : Nonempty (𝔼 k) := ⟨0⟩
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_endIncl.continuousAt (ContinuousLinearEquiv.refl ℝ _)
    (chartAt _ e) (chartAt _ (endIncl e))
    (mem_chart_source _ e) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas e) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro w hw
  rcases e with v | v
  -- near the bottom end
  · rw [ChartedSpace.sum_chartAt_inl] at hw ⊢
    have hmem : w ∈ (chartAt (𝔼 k) v).target := by simpa using hw
    change extChartAt ((𝓡 k).prod (𝓡∂ 1)) ((v, ⊥) : V × Icc (0:ℝ) 1)
      (endIncl (Sum.inl ((chartAt (𝔼 k) v).symm w))) = (w, 0)
    rw [extChartAt_prod]
    refine Prod.ext ?_ ?_
    · change (𝓡 k) ((chartAt (𝔼 k) v) ((chartAt (𝔼 k) v).symm w)) = w
      rw [(chartAt (𝔼 k) v).right_inv hmem]
      rfl
    · ext i
      simp [modelWithCornersEuclideanHalfSpace, IccLeftChart, extChartAt, endIncl]
  -- near the top end
  · rw [ChartedSpace.sum_chartAt_inr] at hw ⊢
    have hmem : w ∈ (chartAt (𝔼 k) v).target := by simpa using hw
    change extChartAt ((𝓡 k).prod (𝓡∂ 1)) ((v, ⊤) : V × Icc (0:ℝ) 1)
      (endIncl (Sum.inr ((chartAt (𝔼 k) v).symm w))) = (w, 0)
    rw [extChartAt_prod]
    refine Prod.ext ?_ ?_
    · change (𝓡 k) ((chartAt (𝔼 k) v) ((chartAt (𝔼 k) v).symm w)) = w
      rw [(chartAt (𝔼 k) v).right_inv hmem]
      rfl
    · ext i
      simp [modelWithCornersEuclideanHalfSpace, IccRightChart, extChartAt, endIncl]

end Cylinder

section Plumbing

instance : Fact (Module.finrank ℝ (𝔼 2) = 1 + 1) where
  out := finrank_euclideanSpace_fin

/-- The unit sphere of `ℝ²`, that is, the circle `S¹`. -/
abbrev Circ : Type :=
  Metric.sphere (0 : 𝔼 2) 1

/-- The rotation `J` of `ℝ²` by a right angle, `J (u₀, u₁) = (-u₁, u₀)`. -/
def quarterTurn :
    𝔼 2 →L[ℝ] 𝔼 2 :=
  (-(EuclideanSpace.proj (1 : Fin 2) : 𝔼 2 →L[ℝ] ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj (0 : Fin 2) : 𝔼 2 →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single 1 1)

lemma quarterTurn_zero (u : 𝔼 2) : (quarterTurn u).ofLp 0 = -u.ofLp 1 := by
  simp [quarterTurn]

lemma quarterTurn_one (u : 𝔼 2) : (quarterTurn u).ofLp 1 = u.ofLp 0 := by
  simp [quarterTurn]

lemma norm_eq_one_iff₂ (u : 𝔼 2) :
    ‖u‖ = 1 ↔ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
  simp only [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma circ_sq (p : Circ) : (p : 𝔼 2).ofLp 0 ^ 2 + (p : 𝔼 2).ofLp 1 ^ 2 = 1 := by
  have hnorm : ‖(p : 𝔼 2)‖ = 1 := norm_eq_of_mem_sphere p
  exact (norm_eq_one_iff₂ _).1 hnorm

/-- The rotation of `ℝ²` through the angle `t`, applied to `u`: `R_t u = cos t • u + sin t • J u`. -/
def rotAmb (u : 𝔼 2) (t : ℝ) : 𝔼 2 :=
  Real.cos t • u + Real.sin t • quarterTurn u

lemma rotAmb_mem (p : Circ) (t : ℝ) :
    rotAmb p t ∈ Metric.sphere (0 : 𝔼 2) 1 := by
  have hp := circ_sq p
  refine mem_sphere_zero_iff_norm.2 ((norm_eq_one_iff₂ _).2 ?_)
  simp only [rotAmb, quarterTurn_zero, quarterTurn_one, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination hp + ((p : 𝔼 2).ofLp 0 ^ 2 + (p : 𝔼 2).ofLp 1 ^ 2) * Real.sin_sq_add_cos_sq t

/-- The rotation action of `ℝ` on the circle, written as a map `S¹ × ℝ → S¹`, `(p, t) ↦ R_t p`. -/
def rot (y : Circ × ℝ) : Circ :=
  ⟨rotAmb y.1 y.2, rotAmb_mem y.1 y.2⟩

lemma rot_zero (p : Circ) : rot (p, 0) = p := by
  refine Subtype.ext ?_
  simp [rot, rotAmb]

lemma contMDiff_rot :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 1) ∞ rot := by
  have hpt : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, 𝔼 2) ∞ fun y : Circ × ℝ => (y.1 : 𝔼 2) :=
    contMDiff_coe_sphere.comp contMDiff_fst
  have hcos : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun y : Circ × ℝ => Real.cos y.2 :=
    (Real.contDiff_cos (n := ∞)).contMDiff.comp contMDiff_snd
  have hsin : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun y : Circ × ℝ => Real.sin y.2 :=
    (Real.contDiff_sin (n := ∞)).contMDiff.comp contMDiff_snd
  have hplane : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, 𝔼 2) ∞ fun y : Circ × ℝ => rotAmb y.1 y.2 :=
    (hcos.smul hpt).add (hsin.smul (quarterTurn.contMDiff.comp hpt))
  exact hplane.codRestrict_sphere fun y => rotAmb_mem y.1 y.2

/-- The rotation-invariant vector field `c • ∂_θ` on `S¹`. Its value at `p` is `c` times the
velocity at `t = 0` of the curve `t ↦ R_t p`. -/
def rotField (p : Circ) (c : ℝ) :
    TangentSpace (𝓡 1) p :=
  mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 1) rot (p, 0) ((0 : 𝔼 1), c)

lemma continuous_rotField :
    Continuous fun y : Circ × ℝ =>
      (⟨y.1, rotField y.1 y.2⟩ : TangentBundle (𝓡 1) Circ) := by
  have hglue : Continuous (equivTangentBundleProd (𝓡 1) Circ 𝓘(ℝ) ℝ).symm := by
    exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  -- compose the tangent map of `rot` with the section `(p, c) ↦ ((p, 0), (0, c))`
  have hsec : Continuous fun y : Circ × ℝ => (equivTangentBundleProd (𝓡 1) Circ 𝓘(ℝ) ℝ).symm
      (Bundle.zeroSection (𝔼 1) (TangentSpace (𝓡 1) : Circ → Type _) y.1,
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm ((0 : ℝ), y.2)) :=
    hglue.comp <| ((Bundle.contMDiff_zeroSection (n := 0) (IB := 𝓡 1) ℝ
      (TangentSpace (𝓡 1) : Circ → Type _)).continuous.comp continuous_fst).prodMk <|
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp <| continuous_const.prodMk
        continuous_snd
  have hdrot := contMDiff_rot.continuous_tangentMap (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  exact (hdrot.comp hsec).congr fun y => Bundle.TotalSpace.ext (rot_zero y.1) HEq.rfl

/-- The derivative of the inclusion `S¹ → ℝ²` takes `rotField p c` to `c • J p`. -/
lemma mfderiv_val_rotField (p : Circ) (c : ℝ) :
    mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) p (rotField p c) =
      c • quarterTurn p := by
  -- first compute the velocity of `t ↦ R_t p` as a curve in the plane
  have hvel : HasDerivAt (fun t : ℝ => Real.cos t • (p : 𝔼 2) + Real.sin t • quarterTurn p)
      (-Real.sin 0 • (p : 𝔼 2) + Real.cos 0 • quarterTurn p) 0 :=
    ((Real.hasDerivAt_cos 0).smul_const _).add <|
      (Real.hasDerivAt_sin 0).smul_const _
  have hplane : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, 𝔼 2)
      (((Subtype.val : Circ → 𝔼 2) ∘ rot) ∘ fun t : ℝ => (p, t)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-Real.sin 0 • (p : 𝔼 2) + Real.cos 0 • quarterTurn p)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hvel.hasFDerivAt
  -- the chain rule gives the same derivative in another form
  have hrot : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 1) rot (p, 0) :=
    contMDiff_rot.contMDiffAt.mdifferentiableAt (by simp)
  have hincl : MDifferentiableAt (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) (rot (p, 0)) :=
    (contMDiff_coe_sphere (m := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hslice : HasMFDerivAt 𝓘(ℝ) ((𝓡 1).prod 𝓘(ℝ))
      (fun t : ℝ => (p, t)) 0 ((0 : ℝ →L[ℝ] 𝔼 1).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const p (0 : ℝ)).prodMk (hasMFDerivAt_id (0 : ℝ))
  have hcomp := ((hincl.comp (p, 0) hrot).hasMFDerivAt.comp (0 : ℝ) hslice)
  -- evaluate both forms at `c`
  have heq := hcomp.mfderiv.symm.trans hplane.mfderiv
  have hc := congrArg (fun T => T c) heq
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at hc
  have hmove := congrArg (fun y : Circ => mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) y
    (show TangentSpace (𝓡 1) y from rotField p c)) (rot_zero p)
  exact hmove.symm.trans (by rw [mfderiv_comp (p, 0) hincl hrot] at hc; exact hc)

/-- The cross product of two vectors in the plane, `u × v = u₀ v₁ - u₁ v₀`. -/
def cross (u v : 𝔼 2) : ℝ :=
  u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0

lemma cross_add (u v w : 𝔼 2) :
    cross u (v + w) = cross u v + cross u w := by
  unfold cross
  simp only [PiLp.add_apply]
  ring

lemma cross_smul (u v : 𝔼 2) (t : ℝ) :
    cross u (t • v) = t * cross u v := by
  unfold cross
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-- The rotation-invariant coordinate on `T_p S¹` that sends `w` to `p × dι w`, with `ι : S¹ → ℝ²`
the inclusion. -/
def circCoord (p : Circ) (w : TangentSpace (𝓡 1) p) : ℝ :=
  cross p (mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) p w)

lemma circCoord_rotField (p : Circ) (c : ℝ) :
    circCoord p (rotField p c) = c := by
  have hp := circ_sq p
  unfold circCoord
  rw [mfderiv_val_rotField]
  simp only [quarterTurn_zero, quarterTurn_one, cross, PiLp.smul_apply, smul_eq_mul]
  linear_combination c * hp

lemma rotField_circCoord (p : Circ) (w : TangentSpace (𝓡 1) p) :
    rotField p (circCoord p w) = w := by
  have hp := circ_sq p
  -- the differential of the inclusion is injective, so we may work in `ℝ²`
  apply injective_mvfderiv_subtypeVal_sphere (n := 1) p
  change mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) p (rotField p (circCoord p w)) =
    mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) p w
  rw [mfderiv_val_rotField]
  set d : 𝔼 2 := mfderiv (𝓡 1) 𝓘(ℝ, 𝔼 2) (Subtype.val : Circ → 𝔼 2) p w with hd
  -- tangent vectors are perpendicular to the radius
  have hperp : d ∈ (ℝ ∙ (p : 𝔼 2))ᗮ :=
    range_mvfderiv_subtypeVal (n := 1) p ▸ LinearMap.mem_range_self _ w
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hperp
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hperp
  change circCoord p w • quarterTurn p = d
  simp only [circCoord, ← hd]
  ext i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [quarterTurn_zero, cross, PiLp.smul_apply, smul_eq_mul]
    linear_combination d.ofLp 0 * hp - (p : 𝔼 2).ofLp 0 * hperp
  · simp only [quarterTurn_one, cross, PiLp.smul_apply, smul_eq_mul]
    linear_combination d.ofLp 1 * hp - (p : 𝔼 2).ofLp 1 * hperp

/-- The total space of the stabilised tangent bundle `TS¹ ⊕ ε⁰` of the circle. -/
abbrev CircTot : Type :=
  Bundle.TotalSpace (𝔼 1 × (Fin 0 → ℝ)) ((TangentSpace (𝓡 1) : Circ → Type _) ×ᵇ
    Trivial Circ (Fin 0 → ℝ))

/-- The rotation-invariant framing of `TS¹ ⊕ ε⁰` as a map of total spaces:
`⟨p, (v, w)⟩ ↦ (p, ((p × dι v) e₀, w))`. -/
def circFwd (z : CircTot) :
    Circ × (𝔼 1 × (Fin 0 → ℝ)) :=
  (z.proj, (circCoord z.proj z.2.1 • EuclideanSpace.single 0 1, z.2.2))

/-- The inverse of `circFwd`; its tangent component is given by `rotField`. -/
def circBwd (y : Circ × (𝔼 1 × (Fin 0 → ℝ))) :
    CircTot :=
  ⟨y.1, (rotField y.1 (y.2.1.ofLp 0), y.2.2)⟩

lemma continuous_circFwd :
    Continuous circFwd := by
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hdiag := (FiberBundle.Prod.isInducing_diag (𝔼 1)
    (TangentSpace (𝓡 1) : Circ → Type _) (Fin 0 → ℝ)
    (Trivial Circ (Fin 0 → ℝ))).continuous
  have htan : Continuous fun z : CircTot => (⟨z.proj, z.2.1⟩ : TangentBundle (𝓡 1) Circ) :=
    continuous_fst.comp hdiag
  -- the coordinate `q × dι v` is a polynomial in the entries of the tangent map of `S¹ ⊂ ℝ²`
  have hcoord : Continuous fun z : TangentBundle (𝓡 1) Circ => circCoord z.1 z.2 := by
    have hincl : Continuous fun z : TangentBundle (𝓡 1) Circ =>
        tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 2) (tangentMap (𝓡 1) 𝓘(ℝ, 𝔼 2)
          (Subtype.val : Circ → 𝔼 2) z) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔼 2)).continuous.comp <|
        (contMDiff_coe_sphere (m := ∞)).continuous_tangentMap hone
    have e₀ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    have e₁ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    exact (((e₀.comp (continuous_fst.comp hincl)).mul (e₁.comp (continuous_snd.comp hincl))).sub
      ((e₁.comp (continuous_fst.comp hincl)).mul (e₀.comp (continuous_snd.comp hincl))))
  have hbase : Continuous fun z : CircTot => z.proj :=
    (FiberBundle.continuous_proj (𝔼 1) (TangentSpace (𝓡 1) : Circ → Type _)).comp htan
  have htriv : Continuous fun z : CircTot => z.2.2 :=
    (continuous_const (y := (0 : Fin 0 → ℝ))).congr <| fun _ =>
      Subsingleton.elim _ _
  exact hbase.prodMk (((hcoord.comp htan).smul continuous_const).prodMk htriv)

lemma continuous_circBwd :
    Continuous circBwd := by
  have hcoef : Continuous fun z : Circ × (𝔼 1 × (Fin 0 → ℝ)) => z.2.1.ofLp 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (continuous_fst.comp continuous_snd)
  have hdiag := FiberBundle.Prod.isInducing_diag (𝔼 1)
    (TangentSpace (𝓡 1) : Circ → Type _) (Fin 0 → ℝ) (Trivial Circ (Fin 0 → ℝ))
  refine hdiag.continuous_iff.2 (Continuous.prodMk ?_ ?_)
  · exact continuous_rotField.comp (continuous_fst.prodMk hcoef)
  · exact (Trivial.homeomorphProd _ _).symm.continuous.comp <| continuous_fst.prodMk <|
      continuous_snd.comp continuous_snd

/-- `circFwd` and `circBwd` assembled into a homeomorphism `TS¹ ⊕ ε⁰ ≅ S¹ × (ℝ¹ × ℝ⁰)`, which
underlies the rotation-invariant framing. -/
def circHomeomorph :
    CircTot ≃ₜ Circ × (𝔼 1 × (Fin 0 → ℝ)) where
  toFun := circFwd
  invFun := circBwd
  left_inv z := by
    have hcoef : (circCoord z.proj z.2.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 =
        circCoord z.proj z.2.1 := by
      rw [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
    refine Bundle.TotalSpace.ext rfl <| heq_of_eq <| Prod.ext ?_ rfl
    change rotField z.proj
      ((circCoord z.proj z.2.1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0) = z.2.1
    rw [hcoef]
    exact rotField_circCoord z.proj z.2.1
  right_inv z := by
    refine Prod.ext rfl <| Prod.ext ?_ rfl
    change circCoord z.1 (rotField z.1 (z.2.1.ofLp 0)) • EuclideanSpace.single 0 1 = z.2.1
    rw [circCoord_rotField]
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one]
  continuous_toFun :=
    continuous_circFwd
  continuous_invFun :=
    continuous_circBwd

/-- The Lie framing of the circle: the rotation-invariant isomorphism `TS¹ ⊕ ε⁰ ≅ ε¹` taking
`∂_θ` to `e₀`. -/
def circFraming :
    Bundle.Framing ℝ (𝔼 1 × (Fin 0 → ℝ)) ((TangentSpace (𝓡 1) : Circ → Type _) ×ᵇ
      Trivial Circ (Fin 0 → ℝ)) :=
  Bundle.Framing.ofHomeomorph circHomeomorph (fun _ => rfl) fun b =>
    { map_add := fun v w => by
        refine Prod.ext ?_ rfl
        change circCoord b (v.1 + w.1) • _ = circCoord b v.1 • _ + circCoord b w.1 • _
        rw [← add_smul]
        congr 1
        simp only [circCoord, map_add]
        exact cross_add _ _ _
      map_smul := fun r v => by
        refine Prod.ext ?_ rfl
        change circCoord b (r • v.1) • _ = r • circCoord b v.1 • _
        rw [smul_smul]
        congr 1
        simp only [circCoord, map_smul]
        exact cross_smul _ _ _ }

end Plumbing

/-- The point `ℝ⁰`, mapped to `PUnit` and stably framed by `pointFraming`.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def framedPoint :
    StablyFramedSingularManifold.{0} PUnit.{1} 0 where
  M := 𝔼 0
  f := fun _ => PUnit.unit
  hf := continuous_const
  framing :=
    Quot.mk _ ⟨0, Quotient.mk _ pointFraming⟩

/-- The circle with its rotation-invariant framing and the identity map `S¹ → S¹`, as a stably
framed closed `1`-manifold over `S¹`. -/
def framedCircle :
    StablyFramedSingularManifold.{0} Circ 1 where
  M := Circ
  f := id
  hf := continuous_id
  framing :=
    Quot.mk _ ⟨0, Quotient.mk _ circFraming⟩

universe u

variable {X : Type*} [TopologicalSpace X]
variable {k : ℕ}

/-- Between two stably framed manifolds over `X` that are both empty, the empty manifold is a
stably framed bordism.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def emptyFramedBordism (P Q : StablyFramedSingularManifold.{0} X k)
    [IsEmpty P.M] [IsEmpty Q.M] : Bordism P Q :=
  haveI : IsEmpty
      (emptyBordism P.toSingularManifold Q.toSingularManifold).W :=
    inferInstanceAs (IsEmpty PEmpty)
  { toBordism :=
      emptyBordism P.toSingularManifold Q.toSingularManifold
    framing :=
      Quot.mk _ ⟨0, Quotient.mk _ emptyFraming⟩
    restrict_inl :=
      ⟨0, emptyFraming, emptyFraming, rfl, stableFraming_eq_of_isEmpty _, fun y =>
        (IsEmpty.false y).elim⟩
    restrict_inr :=
      ⟨0, emptyFraming, emptyFraming, rfl, stableFraming_eq_of_isEmpty _, fun y =>
        (IsEmpty.false y).elim⟩ }

/-- Any two empty stably framed `k`-manifolds over `X` are stably framed bordant over `X`; the
empty bordism is a witness.
Catalogue: ht-def-framed-bordism-over-a-space. -/
theorem framedBordantOver_of_isEmpty
    (P Q : StablyFramedSingularManifold.{0} X k) [IsEmpty P.M] [IsEmpty Q.M] :
    FramedBordantOver P Q :=
  ⟨emptyFramedBordism P Q⟩

/-- Forgetting structure: a stably framed bordism over `X` yields an unoriented bordism over `X`,
whose map `G : W → X` extends `g₀` and `g₁`, together with a stable tangential framing of the
`(k + 1)`-manifold `W`.
Catalogue: ht-def-framed-bordism-over-a-space. -/
theorem FramedBordantOver.exists_framing
    {P Q : StablyFramedSingularManifold.{0} X k} (hPQ : FramedBordantOver P Q) :
    ∃ Z : SingularManifold.Bordism P.toSingularManifold Q.toSingularManifold,
      Nonempty (StableTangentialFraming ((𝓡 k).prod (𝓡∂ 1)) Z.W) := by
  obtain ⟨Y⟩ := hPQ
  exact ⟨Y.toBordism, ⟨Y.framing⟩⟩

/-- The case `X = PUnit`, `k = 0` of the empty stably framed bordism, with both ends `PEmpty`.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def emptyPointBordism :
    letI : ChartedSpace (𝔼 0) PEmpty :=
      ChartedSpace.empty _ _
    Bordism (X := PUnit.{1}) (k := 0)
      { M := PEmpty, f := isEmptyElim
        hf := continuous_of_discreteTopology
        framing := Quot.mk _
          ⟨0, Quotient.mk _ emptyFraming⟩ }
      { M := PEmpty, f := isEmptyElim
        hf := continuous_of_discreteTopology
        framing := Quot.mk _
          ⟨0, Quotient.mk _ emptyFraming⟩ } :=
  letI : ChartedSpace (𝔼 0) PEmpty :=
    ChartedSpace.empty _ _
  @emptyFramedBordism _ _ _ _ _
    (inferInstanceAs (IsEmpty PEmpty)) (inferInstanceAs (IsEmpty PEmpty))

/-- The unoriented bordism over `X` from `(V, g)` to itself given by the cylinder `V × [0, 1]` and
the map `g ∘ pr₁`.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def cylBordism (P : StablyFramedSingularManifold.{u} X k) :
    SingularManifold.Bordism P.toSingularManifold
      P.toSingularManifold where
  W := P.M × Icc (0:ℝ) 1
  F := P.f ∘ Prod.fst
  continuous_F := P.hf.comp continuous_fst
  incl := endIncl
  isSmoothEmbedding_incl := ⟨IsImmersionOfComplement.isImmersion
      (F := 𝔼 1) isImmersionAt_endIncl,
    (continuous_endIncl.isClosedEmbedding
      endIncl_injective).isEmbedding⟩
  range_incl := by
    rw [boundary_product]
    ext ⟨x, τ⟩
    simp only [Set.prod, mem_range, mem_univ, mem_insert_iff, true_and,
      mem_singleton_iff, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨y | y, hy⟩
      · exact Or.inl (congrArg Prod.snd hy).symm
      · exact Or.inr (congrArg Prod.snd hy).symm
    · rintro (rfl | rfl)
      exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr x, rfl⟩]
  F_comp_incl := by
    funext y
    rcases y with y | y <;> rfl

lemma mfderiv_endIncl_inl (P : StablyFramedSingularManifold.{u} X k)
    (x : P.M) (w : TangentSpace (𝓡 k) x) :
    mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inl) x w =
      (show TangentSpace ((𝓡 k).prod (𝓡∂ 1))
        (endIncl (Sum.inl x)) from ((w : 𝔼 k), (0 : 𝔼 1))) := by
  have hderiv : mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inl) x =
      (ContinuousLinearMap.id ℝ (𝔼 k)).prod 0 := ((hasMFDerivAt_id x).prodMk
        (hasMFDerivAt_const (⊥ : Icc (0:ℝ) 1) x)).mfderiv
  rw [hderiv]
  rfl

lemma mfderiv_endIncl_inr (P : StablyFramedSingularManifold.{u} X k)
    (x : P.M) (w : TangentSpace (𝓡 k) x) :
    mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inr) x w =
      (show TangentSpace ((𝓡 k).prod (𝓡∂ 1))
        (endIncl (Sum.inr x)) from ((w : 𝔼 k), (0 : 𝔼 1))) := by
  have hderiv : mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inr) x =
      (ContinuousLinearMap.id ℝ (𝔼 k)).prod 0 := ((hasMFDerivAt_id x).prodMk
        (hasMFDerivAt_const (⊤ : Icc (0:ℝ) 1) x)).mfderiv
  rw [hderiv]
  rfl

/-- Let `(V, γ, g)` be a stably framed manifold over `X` and `Φ` a representative of `γ`. The
cylinder `V × [0, 1]`, with the product framing built from `Φ` and the map `G = g ∘ pr₁`, is a
stably framed bordism over `X` from `(V, γ, g)` to itself (Davis–Kirk, Definition 8.16).
Catalogue: ht-def-framed-bordism-over-a-space. -/
def cylinderBordism (P : StablyFramedSingularManifold.{u} X k)
    {n : ℕ} (Φ : Bundle.Framing ℝ (𝔼 k × (Fin n → ℝ))
      ((TangentSpace (𝓡 k) : P.M → Type _) ×ᵇ Trivial P.M (Fin n → ℝ)))
    (hΦ : P.framing = Quot.mk _ ⟨n, Quotient.mk _ Φ⟩) :
    Bordism P P where
  toBordism := cylBordism P
  framing := Quot.mk _ ⟨n, Quotient.mk _ (cylFraming Φ)⟩
  restrict_inl := by
    refine ⟨n, cylFraming Φ, Φ, rfl, hΦ, fun x v r w => ?_⟩
    -- at `t = 0` the normal coordinate enters with sign `+1`
    have hsum : mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inl) x v +
        (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inl) x) from
          ((0 : 𝔼 k), r • EuclideanSpace.single 0 1)) =
        (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inl) x) from
          ((v : 𝔼 k), r • EuclideanSpace.single 0 1)) := by
      rw [mfderiv_endIncl_inl]
      exact Prod.ext (add_zero _) <| zero_add _
    change (cylFwd Φ (⟨(x, ⊥), (mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inl) x v +
      (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inl) x) from
        ((0 : 𝔼 k), r • EuclideanSpace.single 0 1)), w)⟩ : CylTot k n P.M)).2 = _
    rw [hsum]
    refine Prod.ext (Prod.ext rfl ?hinward) rfl
    change sgnIcc (⊥ : Icc (0:ℝ) 1) • (r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [sgnIcc_bot, one_smul]
  restrict_inr := by
    refine ⟨n, cylFraming Φ, Φ, rfl, hΦ, fun x v r w => ?_⟩
    -- at `t = 1` the sign `-1` cancels that of the outward normal
    have hsum : mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inr) x v +
        (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inr) x) from
          ((0 : 𝔼 k), (-r) • EuclideanSpace.single 0 1)) =
        (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inr) x) from
          ((v : 𝔼 k), (-r) • EuclideanSpace.single 0 1)) := by
      rw [mfderiv_endIncl_inr]
      exact Prod.ext (add_zero _) <| zero_add _
    change (cylFwd Φ (⟨(x, ⊤), (mfderiv (𝓡 k) ((𝓡 k).prod (𝓡∂ 1)) (endIncl ∘ Sum.inr) x v +
      (show TangentSpace ((𝓡 k).prod (𝓡∂ 1)) ((endIncl ∘ Sum.inr) x) from
        ((0 : 𝔼 k), (-r) • EuclideanSpace.single 0 1)), w)⟩ : CylTot k n P.M)).2 = _
    rw [hsum]
    refine Prod.ext (Prod.ext rfl ?houtward) rfl
    change sgnIcc (⊤ : Icc (0:ℝ) 1) • ((-r) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [sgnIcc_top, neg_one_smul, neg_smul, neg_neg]

/-- Reflexivity of stable framed bordism over `X`, witnessed by the cylinder `V × [0, 1]` and its
product framing (characterisation item 1).
Catalogue: ht-def-framed-bordism-over-a-space. -/
theorem framedBordantOver_refl
    (P : StablyFramedSingularManifold.{u} X k) : FramedBordantOver P P := by
  rcases Quot.exists_rep P.framing with ⟨⟨n, γ⟩, hγ⟩
  rcases Quotient.exists_rep γ with ⟨Φ, rfl⟩
  exact ⟨cylinderBordism P Φ hγ.symm⟩

/-- The product-framed cylinder `pt × [0, 1]` over the framed point.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def pointCylinderBordism :
    Bordism framedPoint framedPoint :=
  framedPoint.cylinderBordism pointFraming rfl

/-- The product-framed cylinder `S¹ × [0, 1]` over the framed circle, which is a stably framed
bordism over `S¹` from the framed circle to itself.
Catalogue: ht-def-framed-bordism-over-a-space. -/
def circleCylinderBordism :
    Bordism framedCircle framedCircle :=
  framedCircle.cylinderBordism circFraming rfl

/-- Over `PUnit`, the cylinder `pt × [0, 1]` with the product framing is a stably framed bordism
from the framed point to itself. Both the inward normal `d/dt` at `t = 0` and the outward normal
`-d/dt` at `t = 1` go to `e₀` under the product framing. Restricting the outgoing end along the
inward normal instead would make this fail.
Catalogue: ht-def-framed-bordism-over-a-space. -/
theorem framedBordantOver_framedPoint_self :
    FramedBordantOver framedPoint framedPoint :=
  ⟨pointCylinderBordism⟩

/-- The half turn `R_π : S¹ → S¹`, `q ↦ -q`, as a continuous map. -/
def rotPi : C(Circ, Circ) :=
  ⟨fun x => rot (x, Real.pi), contMDiff_rot.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Pushing the framed circle forward along `R_π : S¹ → S¹` replaces its map by `R_π` and leaves
its framing alone: `[S¹, γ, id] ↦ [S¹, γ, R_π]`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedCircle_map_rotPi :
    (framedCircle.map rotPi).f = (fun y => rot (y, Real.pi)) ∧
      (framedCircle.map rotPi).framing = framedCircle.framing := by
  constructor <;> rfl

/-- In the framed bordism group, the class of the framed point is what the quotient map assigns to
the free generator `framedPoint`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_mk_framedPoint : FramedBordismGroup.mk framedPoint =
    (QuotientAddGroup.mk (FreeAbelianGroup.of framedPoint) :
      FramedBordismGroup.{0} PUnit 0) :=
  rfl

/-- An empty stably framed manifold represents `0` in `Ω^fr_k(X)`, because `∅` is diffeomorphic
to `∅ ⊔ ∅`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_mk_eq_zero_of_isEmpty
    (P : StablyFramedSingularManifold.{0} X k) [IsEmpty P.M] :
    (FramedBordismGroup.mk P : FramedBordismGroup.{0} X k) = 0 := by
  -- the relation `[∅] = [∅] + [∅]`
  have hrel : Rel.{0} X k (.of P) (.of P + .of P) := by
    let ψ : Diffeomorph (𝓡 k) (𝓡 k) (P.M ⊕ P.M) P.M ∞ :=
      ⟨Equiv.equivOfIsEmpty _ _, fun y => isEmptyElim y, fun y => isEmptyElim y⟩
    refine .sum P P P ψ (funext fun y => isEmptyElim y)
      ⟨0, emptyFraming, emptyFraming, emptyFraming, ?_, ?_, ?_,
        fun y => (IsEmpty.false y).elim, fun y => (IsEmpty.false y).elim⟩
    all_goals exact stableFraming_eq_of_isEmpty _
  have hmem : -(FreeAbelianGroup.of P - (FreeAbelianGroup.of P + FreeAbelianGroup.of P)) ∈
      AddSubgroup.closure {c : FreeAbelianGroup (StablyFramedSingularManifold.{0} X k) |
        ∃ a b, Rel.{0} X k a b ∧ c = a - b} :=
    neg_mem (AddSubgroup.subset_closure ⟨_, _, hrel, rfl⟩)
  have hcancel : -(FreeAbelianGroup.of P -
      (FreeAbelianGroup.of P + FreeAbelianGroup.of P)) = FreeAbelianGroup.of P := by abel
  rw [hcancel] at hmem
  exact (QuotientAddGroup.eq_zero_iff _).2 hmem

/-- The class in `Ω^fr_k(X)` depends only on the stably framed bordism class over `X`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_mk_eq_of_framedBordantOver
    {P Q : StablyFramedSingularManifold.{0} X k} (hPQ : FramedBordantOver P Q) :
    (FramedBordismGroup.mk P : FramedBordismGroup.{0} X k) = FramedBordismGroup.mk Q := by
  refine sub_eq_zero.mp ?_
  rw [FramedBordismGroup.mk, FramedBordismGroup.mk, ← QuotientAddGroup.mk_sub,
    QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.subset_closure ⟨_, _, Rel.bordant P Q hPQ, rfl⟩

/-- The group `Ω^fr_k(∅)` is trivial, in accordance with `πᵏˢ(∅₊) = πᵏˢ(pt) = 0` (Davis–Kirk,
Theorem 8.17): it is generated by the classes `FramedBordismGroup.mk s`, and each of them is zero.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_pempty_subsingleton (j : ℕ) :
    Subsingleton (FramedBordismGroup.{0} PEmpty j) := by
  have hgen : ∀ P : StablyFramedSingularManifold.{0} PEmpty j,
      (FramedBordismGroup.mk P : FramedBordismGroup.{0} PEmpty j) = 0 := by
    intro P
    -- a manifold mapping to the empty space is empty
    have : IsEmpty P.M := ⟨fun y => isEmptyElim (P.f y)⟩
    exact framedBordismGroup_mk_eq_zero_of_isEmpty P
  have hzero : ∀ c : FreeAbelianGroup (StablyFramedSingularManifold.{0} PEmpty j),
      (QuotientAddGroup.mk c : FramedBordismGroup.{0} PEmpty j) = 0 := by
    intro c
    refine FreeAbelianGroup.induction_on c rfl (fun P => ?_) (fun P hP => ?_)
      (fun a b ha hb => ?_)
    · exact hgen P
    · rw [QuotientAddGroup.mk_neg, hP, neg_zero]
    · rw [QuotientAddGroup.mk_add, ha, hb, add_zero]
  refine subsingleton_of_forall_eq 0 fun q => ?_
  induction q using QuotientAddGroup.induction_on
  exact hzero _

/-- Along the rotation `R_π : S¹ → S¹`, the pushforward on `Ω^fr_1(S¹)` is the map which
`FreeAbelianGroup.map (· .map f)` induces on quotients through `QuotientAddGroup.map`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_map_rotPi_eq (hle :
      AddSubgroup.closure {c | ∃ a b, Rel.{0} Circ 1 a b ∧ c = a - b} ≤
        (AddSubgroup.closure {c | ∃ a b, Rel.{0} Circ 1 a b ∧ c = a - b}).comap
          (FreeAbelianGroup.map fun P => P.map rotPi)) :
    (FramedBordismGroup.map rotPi : FramedBordismGroup.{0} Circ 1 →+
        FramedBordismGroup.{0} Circ 1) =
      QuotientAddGroup.map (AddSubgroup.closure {c | ∃ a b, Rel.{0} Circ 1 a b ∧ c = a - b})
        (AddSubgroup.closure {c | ∃ a b, Rel.{0} Circ 1 a b ∧ c = a - b})
        (FreeAbelianGroup.map fun P => P.map rotPi) hle :=
  rfl

/-- On classes the pushforward is composition with `f`: `f_* [V, γ, g] = [V, γ, f ∘ g]`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_map_mk {Z : Type*} [TopologicalSpace Z]
    (φ : C(X, Z)) (P : StablyFramedSingularManifold.{0} X k) :
    FramedBordismGroup.map φ (FramedBordismGroup.mk P) = FramedBordismGroup.mk (P.map φ) := by
  rw [FramedBordismGroup.map, FramedBordismGroup.mk, FramedBordismGroup.mk,
    QuotientAddGroup.map_mk, FreeAbelianGroup.map_of_apply]

/-- The case of the framed circle and the rotation `R_π`: in `Ω^fr_1(S¹)` one has
`R_π* [S¹, γ, id] = [S¹, γ, R_π]`.
Catalogue: ht-def-framed-bordism-group. -/
theorem framedBordismGroup_map_rotPi_mk_framedCircle : FramedBordismGroup.map rotPi
    (FramedBordismGroup.mk framedCircle) = FramedBordismGroup.mk (framedCircle.map rotPi) := by
  exact framedBordismGroup_map_mk rotPi framedCircle

end StablyFramedSingularManifold

namespace UnorientedBordismInvariant

variable {A : Type*} [AddCommGroup A] {d : ℕ}

/-- Unoriented bordism invariants take the value `0` on the empty `n`-manifold. Indeed the empty
bordism gives `[∅] = [∅ ⊔ ∅]`, while `[∅ ⊔ ∅] = 2 [∅]`.
Catalogue: ht-def-unoriented-bordism-invariant. -/
theorem map_isEmpty (χ : UnorientedBordismInvariant.{0} A d)
    (V : SingularManifold.{0} PUnit.{1} ∞ (𝓡 d)) [IsEmpty V.M] [T2Space V.M] :
    χ (UnorientedBordismGroup.mk V) = 0 := by
  have hempty : IsEmpty (V.sum V).M := inferInstanceAs (IsEmpty (V.M ⊕ V.M))
  have hT2 : T2Space (V.sum V).M := inferInstanceAs (T2Space (V.M ⊕ V.M))
  -- the disjoint union relation
  have hdouble : (UnorientedBordismGroup.mk (V.sum V) :
      UnorientedCobordismGroup.{0} PUnit.{1} d) -
        UnorientedBordismGroup.mk V - UnorientedBordismGroup.mk V = 0 := by
    rw [UnorientedBordismGroup.mk, UnorientedBordismGroup.mk]
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure
      (Or.inr ⟨⟨V.sum V, inferInstance⟩, ⟨V, inferInstance⟩, ⟨V, inferInstance⟩, rfl, rfl⟩)
  -- the bordism relation
  have hbord : (UnorientedBordismGroup.mk V : UnorientedCobordismGroup.{0} PUnit.{1} d) =
      UnorientedBordismGroup.mk (V.sum V) := by
    rw [← sub_eq_zero, UnorientedBordismGroup.mk, UnorientedBordismGroup.mk,
      ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure <| Or.inl ⟨⟨V, inferInstance⟩,
      ⟨V.sum V, inferInstance⟩, ⟨StablyFramedSingularManifold.emptyBordism _ _⟩, rfl⟩
  rw [← hbord, sub_self, zero_sub, neg_eq_zero] at hdouble
  rw [hdouble, map_zero]

/-- Unoriented bordism invariants turn disjoint unions into sums:
`w [M ⊔ N] = w [M] + w [N]`.
Catalogue: ht-def-unoriented-bordism-invariant. -/
theorem map_sum (χ : UnorientedBordismInvariant.{0} A d)
    (V W : SingularManifold.{0} PUnit.{1} ∞ (𝓡 d)) [T2Space V.M] [T2Space W.M]
    [T2Space (V.sum W).M] :
    χ (UnorientedBordismGroup.mk (V.sum W)) =
      χ (UnorientedBordismGroup.mk V) + χ (UnorientedBordismGroup.mk W) := by
  have hrel : (UnorientedBordismGroup.mk (V.sum W) :
      UnorientedCobordismGroup.{0} PUnit.{1} d) -
        UnorientedBordismGroup.mk V - UnorientedBordismGroup.mk W = 0 := by
    rw [UnorientedBordismGroup.mk, UnorientedBordismGroup.mk, UnorientedBordismGroup.mk]
    rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.subset_closure
      (Or.inr ⟨⟨V.sum W, inferInstance⟩, ⟨V, inferInstance⟩, ⟨W, inferInstance⟩, rfl, rfl⟩)
  rw [sub_sub, sub_eq_zero] at hrel
  rw [hrel, map_add]

end UnorientedBordismInvariant

end

