/-
Sectors between defects.
-/
import Canon.ConformalNet.Defect

/-!
# Sectors

The circle is `ℝ / 4ℤ`, oriented as the line. Its defect points are `0`, above, and `2`, below;
`(-2, 0)` is white and `(0, 2)` is black. The coordinate of the upper defect point is `t` and that
of the lower one is `2 - t`, so that a bicoloured interval around the lower point carries the
orientation opposite to its coordinate. The upper half is `[-1, 1]`, and the lower half is the
same segment in the lower coordinate.

## Main definitions

* `ConformalNet.Sector`: sectors between two defects.
* `ConformalNet.Sector.Hom`: intertwiners.
* `ConformalNet.Sector.IsVacuum`: vacuum sectors.
* `ConformalNet.Sector.IsVerticalFusion`: vertical fusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section ComposedHom

variable {M N : VonNeumannAlgCat.{0}} {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] {p : Prop}

omit [CompleteSpace K] in
/-- A normal map followed by a normal map is normal. -/
theorem isNormalMap_comp {φ : M.Elements → N.Elements} {π : N.Elements → (K →L[ℂ] K)}
    (hφ : IsNormalMap fun x => ((φ x : N.Elements) : N.space →L[ℂ] N.space))
    (hπ : IsNormalMap π) : IsNormalMap (M := M.alg) fun x => π (φ x) :=
  ⟨fun x => (hπ.1 _).trans (hφ.1 x),
    fun x hx => (hπ.2 (φ x) ((hφ.1 x).trans hx)).comp <| Filter.tendsto_inf.2
      ⟨Filter.tendsto_comap_iff.2 (hφ.2 x hx), Filter.tendsto_principal.2 <|
        Filter.mem_inf_of_right <| Filter.mem_principal.2 fun y hy => (hφ.1 y).trans hy⟩⟩

/-- A representation composed with an antihomomorphism, as a homomorphism into the opposite
algebra of operators. -/
def opHom (π : N.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) (φ : M.Elements →ₗ[ℂ] N.Elements)
    (h : IsOrientedHom p φ) (hp : ¬ p) : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ where
  toFun x := MulOpposite.op (π (φ x))
  map_one' := by rw [h.map_one, map_one, MulOpposite.op_one]
  map_mul' x y := by rw [h.map_mul_rev hp, map_mul, MulOpposite.op_mul]
  map_zero' := by rw [map_zero, map_zero, MulOpposite.op_zero]
  map_add' x y := by rw [map_add, map_add, MulOpposite.op_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h.map_one,
      map_smul, map_one, MulOpposite.op_smul, MulOpposite.op_one]
  map_star' x := by rw [h.map_star, map_star, MulOpposite.op_star]

/-- A representation composed with a homomorphism. -/
def compHom (π : N.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) (φ : M.Elements →ₗ[ℂ] N.Elements)
    (h : IsOrientedHom p φ) (hp : p) : M.Elements →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun x := π (φ x)
  map_one' := by rw [h.map_one, map_one]
  map_mul' x y := by rw [h.map_mul hp, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h.map_one,
      map_smul, map_one]
  map_star' x := by rw [h.map_star, map_star]

end ComposedHom

namespace BiInterval

/-- The upper half of the standard circle, in the coordinate of the upper defect point; with the
other orientation it is the lower half, in the coordinate of the lower defect point. -/
def standard : BiInterval := ⟨⟨-1, 1, by norm_num⟩, by norm_num, by norm_num, true⟩

/-- A bicoloured interval of the circle around the upper defect point that avoids the lower one,
oriented as the circle. -/
def IsUpper (I : BiInterval) : Prop := I.positive = true ∧ -2 < I.lo ∧ I.hi < 2

/-- A bicoloured interval around the lower defect point that avoids the upper one, in the lower
coordinate and oriented as the circle. -/
def IsLower (I : BiInterval) : Prop := I.positive = false ∧ -2 < I.lo ∧ I.hi < 2

theorem isUpper_standard : standard.IsUpper := ⟨rfl, by norm_num [standard], by norm_num [standard]⟩

theorem isLower_standard_reverse : standard.reverse.IsLower :=
  ⟨rfl, by norm_num [standard, reverse], by norm_num [standard, reverse]⟩

/-- A white interval included in a bicoloured one. -/
def WhiteEmb.incl {J : Interval} {I : BiInterval} (h₁ : I.lo ≤ J.lo) (h₂ : J.hi < 0) :
    WhiteEmb J I :=
  ⟨Interval.Emb.incl h₁ (h₂.le.trans I.hi_pos.le), fun x => x.2.2.trans_lt h₂⟩

/-- A black interval included in a bicoloured one. -/
def BlackEmb.incl {J : Interval} {I : BiInterval} (h₁ : 0 < J.lo) (h₂ : J.hi ≤ I.hi) :
    BlackEmb J I :=
  ⟨Interval.Emb.incl (I.lo_neg.le.trans h₁.le) h₂, fun x => h₁.trans_le x.2.1⟩

/-- A white interval of the circle in a bicoloured interval around the lower defect point: in the
lower coordinate it is reflected about `-1`. -/
def WhiteEmb.below {J : Interval} {I : BiInterval} (h₁ : -2 < J.lo) (h₂ : I.lo ≤ -2 - J.hi) :
    WhiteEmb J I :=
  ⟨Interval.Emb.reflect (-2) h₂ (by linarith [I.hi_pos]), fun x => by
    show (-2 : ℝ) - x < 0
    linarith [x.2.1]⟩

/-- A black interval of the circle in a bicoloured interval around the lower defect point: in the
lower coordinate it is reflected about `1`. -/
def BlackEmb.below {J : Interval} {I : BiInterval} (h₁ : J.hi < 2) (h₂ : 2 - J.lo ≤ I.hi) :
    BlackEmb J I :=
  ⟨Interval.Emb.reflect 2 (by linarith [I.lo_neg]) h₂, fun x => by
    show (0 : ℝ) < 2 - x
    linarith [x.2.2]⟩

end BiInterval

namespace Interval

/-- An interval of the white half of the circle. -/
def IsWhite (J : Interval) : Prop := -2 < J.lo ∧ J.hi < 0

/-- An interval of the black half of the circle. -/
def IsBlack (J : Interval) : Prop := 0 < J.lo ∧ J.hi < 2

end Interval

variable {A B : Net}

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A sector between defects `D` and `E` from `A` to `B`: a Hilbert space on which the algebras of
all intervals of the bicoloured circle act normally, `A` on white ones, `B` on black ones, `D` on
those around the upper and `E` on those around the lower defect point; the actions restrict to
one another along inclusions and commute for intervals with disjoint interiors.

See more: bdh-conformal-nets-iv p.9
See more: bdh-conformal-nets-v p.7
Convention: the circle is the line modulo four with defect points at zero and two, a scaling of the hexagon of the source; an interval is recorded in the coordinate of the defect point that it contains, a monochrome one in the upper coordinate; D and E are any bicoloured nets, meant for defects. -/
structure Sector (D E : BicolouredNet A B) where
  /-- The Hilbert space. -/
  space : Type
  [normedAddCommGroup : NormedAddCommGroup space]
  [innerProductSpace : InnerProductSpace ℂ space]
  [completeSpace : CompleteSpace space]
  /-- The action of a white interval. -/
  white : ∀ J : Interval, J.IsWhite → ((A.alg J).Elements →⋆ₐ[ℂ] (space →L[ℂ] space))
  /-- The action of a black interval. -/
  black : ∀ J : Interval, J.IsBlack → ((B.alg J).Elements →⋆ₐ[ℂ] (space →L[ℂ] space))
  /-- The action of an interval around the upper defect point. -/
  upper : ∀ I : BiInterval, I.IsUpper → ((D.alg I).Elements →⋆ₐ[ℂ] (space →L[ℂ] space))
  /-- The action of an interval around the lower defect point. -/
  lower : ∀ I : BiInterval, I.IsLower → ((E.alg I).Elements →⋆ₐ[ℂ] (space →L[ℂ] space))
  /-- The white actions are normal. -/
  white_normal : ∀ J h, IsNormalMap fun x => white J h x
  /-- The black actions are normal. -/
  black_normal : ∀ J h, IsNormalMap fun x => black J h x
  /-- The upper actions are normal. -/
  upper_normal : ∀ I h, IsNormalMap fun x => upper I h x
  /-- The lower actions are normal. -/
  lower_normal : ∀ I h, IsNormalMap fun x => lower I h x
  /-- Isotony of white intervals. -/
  white_incl : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite)
    (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) x,
      white K hK (A.map (Interval.Emb.incl h₁ h₂) x) = white J hJ x
  /-- Isotony of black intervals. -/
  black_incl : ∀ {J K : Interval} (hJ : J.IsBlack) (hK : K.IsBlack)
    (h₁ : K.lo ≤ J.lo) (h₂ : J.hi ≤ K.hi) x,
      black K hK (B.map (Interval.Emb.incl h₁ h₂) x) = black J hJ x
  /-- Isotony around the upper defect point. -/
  upper_incl : ∀ {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper)
    (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) x,
      upper K hK (D.map (BiInterval.Emb.incl h₁ h₂) x) = upper I hI x
  /-- Isotony around the lower defect point. -/
  lower_incl : ∀ {I K : BiInterval} (hI : I.IsLower) (hK : K.IsLower)
    (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) x,
      lower K hK (E.map (BiInterval.Emb.incl h₁ h₂) x) = lower I hI x
  /-- A white interval inside one around the upper defect point. -/
  upper_white : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper)
    (h : I.lo ≤ J.lo) x, upper I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) = white J hJ x
  /-- A black interval inside one around the upper defect point. -/
  upper_black : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsUpper)
    (h : J.hi ≤ I.hi) x, upper I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) = black J hJ x
  /-- A white interval inside one around the lower defect point. -/
  lower_white : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsLower)
    (h : I.lo ≤ -2 - J.hi) x,
      lower I hI (E.white (BiInterval.WhiteEmb.below hJ.1 h) x) = white J hJ x
  /-- A black interval inside one around the lower defect point. -/
  lower_black : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsLower)
    (h : 2 - J.lo ≤ I.hi) x,
      lower I hI (E.black (BiInterval.BlackEmb.below hJ.2 h) x) = black J hJ x
  /-- Locality of two white intervals. -/
  white_white_comm : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite), J.hi ≤ K.lo →
    ∀ x y, white J hJ x * white K hK y = white K hK y * white J hJ x
  /-- Locality of two black intervals. -/
  black_black_comm : ∀ {J K : Interval} (hJ : J.IsBlack) (hK : K.IsBlack), J.hi ≤ K.lo →
    ∀ x y, black J hJ x * black K hK y = black K hK y * black J hJ x
  /-- Locality of a white and a black interval. -/
  white_black_comm : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsBlack) x y,
    white J hJ x * black K hK y = black K hK y * white J hJ x
  /-- Locality of a white interval and one around the upper defect point. -/
  white_upper_comm : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper),
    J.hi ≤ I.lo → ∀ x y, white J hJ x * upper I hI y = upper I hI y * white J hJ x
  /-- Locality of a black interval and one around the upper defect point. -/
  black_upper_comm : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsUpper),
    I.hi ≤ J.lo → ∀ x y, black J hJ x * upper I hI y = upper I hI y * black J hJ x
  /-- Locality of a white interval and one around the lower defect point. -/
  white_lower_comm : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsWhite) (hI : I.IsLower),
    -2 - J.lo ≤ I.lo → ∀ x y, white J hJ x * lower I hI y = lower I hI y * white J hJ x
  /-- Locality of a black interval and one around the lower defect point. -/
  black_lower_comm : ∀ {J : Interval} {I : BiInterval} (hJ : J.IsBlack) (hI : I.IsLower),
    I.hi ≤ 2 - J.hi → ∀ x y, black J hJ x * lower I hI y = lower I hI y * black J hJ x
  /-- Locality of intervals around the two defect points. -/
  upper_lower_comm : ∀ {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsLower),
    I.hi + K.hi ≤ 2 → -2 ≤ I.lo + K.lo →
      ∀ x y, upper I hI x * lower K hK y = lower K hK y * upper I hI x

/-- The norm of the Hilbert space of a sector. -/
instance {D E : BicolouredNet A B} (H : Sector D E) : NormedAddCommGroup H.space :=
  H.normedAddCommGroup

/-- The inner product of the Hilbert space of a sector. -/
instance {D E : BicolouredNet A B} (H : Sector D E) : InnerProductSpace ℂ H.space :=
  H.innerProductSpace

/-- The completeness of the Hilbert space of a sector. -/
instance {D E : BicolouredNet A B} (H : Sector D E) : CompleteSpace H.space := H.completeSpace

namespace Sector

variable {D E : BicolouredNet A B}

/-- An intertwiner: a bounded linear map that commutes with the actions of all intervals.

See more: bdh-conformal-nets-iv p.9 -/
structure Hom (H K : Sector D E) where
  /-- The linear map. -/
  toCLM : H.space →L[ℂ] K.space
  /-- It commutes with white intervals. -/
  comm_white : ∀ J h x, toCLM ∘L H.white J h x = K.white J h x ∘L toCLM
  /-- It commutes with black intervals. -/
  comm_black : ∀ J h x, toCLM ∘L H.black J h x = K.black J h x ∘L toCLM
  /-- It commutes with intervals around the upper defect point. -/
  comm_upper : ∀ I h x, toCLM ∘L H.upper I h x = K.upper I h x ∘L toCLM
  /-- It commutes with intervals around the lower defect point. -/
  comm_lower : ∀ I h x, toCLM ∘L H.lower I h x = K.lower I h x ∘L toCLM

/-- A sector as a bimodule: the upper half acts from the left and the lower half, through the
identity of the coordinate, from the right.

See more: bdh-conformal-nets-v p.6 -/
def toBimodule (H : Sector D E) :
    Bimodule (D.alg BiInterval.standard).alg (E.alg BiInterval.standard).alg where
  space := H.space
  left := H.upper _ BiInterval.isUpper_standard
  right := opHom (H.lower _ BiInterval.isLower_standard_reverse)
    (E.map BiInterval.standard.flip) (E.map_oriented _) (BiInterval.not_isPreserving_flip _)
  left_normal := H.upper_normal _ _
  right_normal := isNormalMap_comp (φ := fun y => E.map BiInterval.standard.flip y)
    (π := fun z => H.lower _ BiInterval.isLower_standard_reverse z) (E.map_oriented _).normal
    (H.lower_normal _ _)
  left_right_comm x y :=
    H.upper_lower_comm _ _ (by norm_num [BiInterval.standard, BiInterval.reverse])
      (by norm_num [BiInterval.standard, BiInterval.reverse]) x _

end Sector

end ConformalNet

namespace VonNeumannAlgebra.Bimodule

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- Two bimodules are unitarily equivalent: a unitary commutes with both actions. -/
def IsUnitarilyEquivalent (X Y : Bimodule M N) : Prop :=
  ∃ U : X.space ≃ₗᵢ[ℂ] Y.space, (∀ x ξ, U (X.left x ξ) = Y.left x (U ξ)) ∧
    ∀ y ξ, U ((X.right y).unop ξ) = (Y.right y).unop (U ξ)

end VonNeumannAlgebra.Bimodule

namespace ConformalNet.Sector

variable {A B : Net} {D E F : BicolouredNet A B}

/-- A vacuum sector of a defect: the standard form of the algebra of the upper half, on which the
upper half acts from the left and the lower half, through the reflection, from the right.

See more: bdh-conformal-nets-iv p.12
Convention: only the actions of the two halves are prescribed, which, when D is a defect, determines those of all intervals by strong additivity; D is any bicoloured net; the standard form is any one, all being isomorphic. -/
def IsVacuum (H : Sector D D) : Prop :=
  ∃ S : StandardForm (D.alg BiInterval.standard).alg,
    S.toBimodule.IsUnitarilyEquivalent H.toBimodule

/-- `L` is the vertical fusion of `H` and `K`: the Connes fusion of the two over the algebra of
the half circle along which they are glued.

See more: bdh-conformal-nets-iv p.12
Convention: a fusion is known up to unitary equivalence, so it is a relation, not a choice of Hilbert space; when the nets are defects, by strong additivity the actions of the two halves determine the rest. -/
def IsVerticalFusion (H : Sector D E) (K : Sector E F) (L : Sector D F) : Prop :=
  ∃ (S : StandardForm (E.alg BiInterval.standard).alg)
    (R : RelativeTensorProduct S H.toBimodule K.toBimodule),
    R.toBimodule.IsUnitarilyEquivalent L.toBimodule

end ConformalNet.Sector
