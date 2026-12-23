/-
The tensor product of two defects is a defect.
-/
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectTensor
import Canon.Lemmas.ConformalNet.HomLinear
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# The tensor product of two defects is a defect

The images of white, black and bicoloured intervals in a tensor product of defects are generated
by the images in the two factors. So locality and strong additivity hold factor by factor, and the
vacuum sector axiom follows from tensor products of standard forms, which need separable spaces.

## Main results

* `ConformalNet.BicolouredNet.TensorProduct.apply_mem`: maps out of a product of defects are
  controlled by the two factors.
* `ConformalNet.BicolouredNet.TensorProduct.isDefect`: the product of two defects is a defect.
-/

open Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

attribute [local instance 2000] homFunCoe normalFunCoe actFunCoe rightActFunCoe

namespace FieldTheoryResults.ConformalNets

open ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- Extensions to a double of two nets give one of their tensor product, on any algebra identified
with the tensor product of two algebras on separable spaces. -/
theorem extendsToDouble_of_tensor {A A' P : Net} (τ : Net.TensorProduct A A' P)
    {M₁ M₂ M : VonNeumannAlgCat.{0}} [TopologicalSpace.SeparableSpace M₁.space]
    [TopologicalSpace.SeparableSpace M₂.space]
    (e : NormalStarAlgHom M.alg (spatialTensor M₁.alg M₂.alg))
    (he : Function.Bijective e.toStarAlgHom) {K D : Interval} (s ρ : Interval.Emb K D)
    (hs : s.IsPreserving) (hρ : ¬ ρ.IsPreserving)
    (w₁ : (A.alg K).Elements →ₗ[ℂ] M₁.Elements) (w₂ : (A'.alg K).Elements →ₗ[ℂ] M₂.Elements)
    {w : (P.alg K).Elements →ₗ[ℂ] M.Elements} (hw : IsOrientedHom True w)
    (hwl : ∀ z x, τ.iso K z = leftFactor _ x → e (w z) = leftFactor _ (w₁ x))
    (hwr : ∀ z y, τ.iso K z = rightFactor _ y → e (w z) = rightFactor _ (w₂ y))
    (h₁ : A.ExtendsToDouble M₁ w₁ s ρ) (h₂ : A'.ExtendsToDouble M₂ w₂ s ρ) :
    P.ExtendsToDouble M w s ρ := by
  obtain ⟨SA, ΦA, hΦA, hAl, hAr⟩ := h₁
  obtain ⟨SB, ΦB, hΦB, hBl, hBr⟩ := h₂
  refine (SA.exists_tensor SB).elim fun S hS => hS.elim fun U hU => ?_
  obtain ⟨hSl, hSr, hSl', hSr', -⟩ := hU
  refine (exists_rep_spatialTensor ΦA hΦA ΦB hΦB).elim fun Ψ hΨ => ?_
  obtain ⟨hΨn, hΨl, hΨr⟩ := hΨ
  let Φ : (spatialTensor (A.alg D).alg (A'.alg D).alg).toStarSubalgebra →⋆ₐ[ℂ]
      (S.space →L[ℂ] S.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp Ψ
  have hval : ∀ z v, U (Φ z v) = Ψ z (U v) := fun z v => U.apply_symm_apply _
  let u : S.space →L[ℂ] HilbertTensor SA.space SB.space :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact (U.norm_map v).le
  have hΦe : (fun z => Φ z) = fun z => u.adjoint ∘L Ψ z ∘L u := funext fun z =>
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      show ⟪w, Φ z v⟫_ℂ = ⟪w, u.adjoint (Ψ z (u v))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (U.inner_map_map _ _).symm.trans (congrArg _ (hval z v))
  refine τ.extendsToDouble hw s ρ hs hρ (S.pullback e he) Φ (hΦe ▸ hΨn.compress u hu)
    (fun z x hz => ⟨?_, ?_⟩) fun z y hz => ⟨?_, ?_⟩
  all_goals refine ContinuousLinearMap.ext fun (v : S.space) => U.injective ((hval _ v).trans ?_)
  · show _ = U (S.rep (e (w z)) v)
    rw [hwl z x hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨl _).trans (congrArg leftAmp (hAl x)))).trans (hSl _ v).symm
  · show _ = U ((S.right (e (w z))).unop v)
    rw [hwl z x hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨl _).trans (congrArg leftAmp (hAr x)))).trans (hSl' _ v).symm
  · show _ = U (S.rep (e (w z)) v)
    rw [hwr z y hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨr _).trans (congrArg rightAmp (hBl y)))).trans (hSr _ v).symm
  · show _ = U ((S.right (e (w z))).unop v)
    rw [hwr z y hz]
    exact (congrArg (fun a : HilbertTensor SA.space SB.space →L[ℂ] _ => a (U v))
      ((hΨr _).trans (congrArg rightAmp (hBr y)))).trans (hSr' _ v).symm

end FieldTheoryResults.ConformalNets

namespace ConformalNet.BicolouredNet.TensorProduct

open ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D : BicolouredNet A B} {D' : BicolouredNet A' B'} {F : BicolouredNet P Q}
  (π : BicolouredNet.TensorProduct τ σ D D' F) {M : VonNeumannAlgCat.{0}} {I K : BiInterval}

/-- An inverse of the identification of a product of defects with the spatial tensor product. -/
def inverse (I : BiInterval) :
    NormalStarAlgHom (spatialTensor (D.alg I).alg (D'.alg I).alg) (F.alg I).alg :=
  ((π.iso I).exists_inverse (π.bijective I)).choose

/-- The inverse undoes the identification. -/
theorem inverse_iso (z : (F.alg I).Elements) : π.inverse I (π.iso I z) = z :=
  congrArg (fun f => f z) ((π.iso I).exists_inverse (π.bijective I)).choose_spec.1

/-- The identification undoes the inverse. -/
theorem iso_inverse (w : (spatialTensor (D.alg I).alg (D'.alg I).alg).toStarSubalgebra) :
    π.iso I (π.inverse I w) = w :=
  congrArg (fun f => f w) ((π.iso I).exists_inverse (π.bijective I)).choose_spec.2

/-- The first factor inside a product of defects. -/
def embLeft (I : BiInterval) : NormalStarAlgHom (D.alg I).alg (F.alg I).alg :=
  (π.inverse I).comp (leftFactorHom (D.alg I).alg (D'.alg I).alg)

/-- The second factor inside a product of defects. -/
def embRight (I : BiInterval) : NormalStarAlgHom (D'.alg I).alg (F.alg I).alg :=
  (π.inverse I).comp (rightFactorHom (D.alg I).alg (D'.alg I).alg)

/-- An element read as one of the first factor lies in its image. -/
theorem eq_embLeft {z : (F.alg I).Elements} {x : (D.alg I).Elements}
    (h : π.iso I z = leftFactor _ x) : z = π.embLeft I x :=
  (π.inverse_iso z).symm.trans (congrArg (π.inverse I) h)

/-- An element read as one of the second factor lies in its image. -/
theorem eq_embRight {z : (F.alg I).Elements} {y : (D'.alg I).Elements}
    (h : π.iso I z = rightFactor _ y) : z = π.embRight I y :=
  (π.inverse_iso z).symm.trans (congrArg (π.inverse I) h)

/-- An embedding of bicoloured intervals on the first factor. -/
theorem map_embLeft (f : BiInterval.Emb I K) (x : (D.alg I).Elements) :
    F.map f (π.embLeft I x) = π.embLeft K (D.map f x) :=
  π.eq_embLeft (π.map_left f _ x (π.iso_inverse _))

/-- An embedding of bicoloured intervals on the second factor. -/
theorem map_embRight (f : BiInterval.Emb I K) (y : (D'.alg I).Elements) :
    F.map f (π.embRight I y) = π.embRight K (D'.map f y) :=
  π.eq_embRight (π.map_right f _ y (π.iso_inverse _))

/-- A white interval meets the whole image of the first factor. -/
theorem exists_white_embLeft {L : Interval} (g : BiInterval.WhiteEmb L I)
    (x : (A.alg L).Elements) : ∃ z, F.white g z = π.embLeft I (D.white g x) := by
  obtain ⟨z, hz⟩ := (τ.bijective L).2 (leftFactor _ x)
  exact ⟨z, π.eq_embLeft (π.white_left g z x hz)⟩

/-- A white interval meets the whole image of the second factor. -/
theorem exists_white_embRight {L : Interval} (g : BiInterval.WhiteEmb L I)
    (y : (A'.alg L).Elements) : ∃ z, F.white g z = π.embRight I (D'.white g y) := by
  obtain ⟨z, hz⟩ := (τ.bijective L).2 (rightFactor _ y)
  exact ⟨z, π.eq_embRight (π.white_right g z y hz)⟩

/-- A black interval meets the whole image of the first factor. -/
theorem exists_black_embLeft {L : Interval} (g : BiInterval.BlackEmb L I)
    (x : (B.alg L).Elements) : ∃ z, F.black g z = π.embLeft I (D.black g x) := by
  obtain ⟨z, hz⟩ := (σ.bijective L).2 (leftFactor _ x)
  exact ⟨z, π.eq_embLeft (π.black_left g z x hz)⟩

/-- A black interval meets the whole image of the second factor. -/
theorem exists_black_embRight {L : Interval} (g : BiInterval.BlackEmb L I)
    (y : (B'.alg L).Elements) : ∃ z, F.black g z = π.embRight I (D'.black g y) := by
  obtain ⟨z, hz⟩ := (σ.bijective L).2 (rightFactor _ y)
  exact ⟨z, π.eq_embRight (π.black_right g z y hz)⟩

/-- A von Neumann algebra that holds the images of the two factors holds the image of an oriented
map out of a product of defects. -/
theorem apply_mem {p : Prop} {φ : (F.alg I).Elements →ₗ[ℂ] M.Elements} (hφ : IsOrientedHom p φ)
    (R : VonNeumannAlgebra M.space) (hl : ∀ x, (φ (π.embLeft I x)).1 ∈ R)
    (hr : ∀ y, (φ (π.embRight I y)).1 ∈ R) (z : (F.alg I).Elements) : (φ z).1 ∈ R := by
  have key : ∀ {J : BiInterval} {φ : (F.alg J).Elements →ₗ[ℂ] M.Elements},
      IsOrientedHom True φ → (∀ x, (φ (π.embLeft J x)).1 ∈ R) →
      (∀ y, (φ (π.embRight J y)).1 ∈ R) → ∀ z, (φ z).1 ∈ R := by
    intro J φ hφ hl hr z
    let f := (hφ.toNormalStarAlgHom True.intro).comp (π.inverse J)
    have h := IsNormalMap.apply_mem_of_generators
      (M := spatialTensor (D.alg J).alg (D'.alg J).alg)
      (S := tensorGenerators (D.alg J).alg (D'.alg J).alg) le_rfl f.rep f.isNormal R (by
        rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
        · exact ⟨leftFactor _ ⟨x, hx⟩, rfl, hl ⟨x, hx⟩⟩
        · exact ⟨rightFactor _ ⟨y, hy⟩, rfl, hr ⟨y, hy⟩⟩) (π.iso J z)
    rw [← π.inverse_iso z]
    exact h
  by_cases hp : p
  · exact key (φ := φ) ⟨hφ.map_one, hφ.map_star, fun _ => hφ.map_mul hp,
      fun h => absurd True.intro h, hφ.normal⟩ hl hr z
  -- otherwise read the interval with the opposite orientation
  let b : BiInterval.Emb I.reverse I := ⟨Interval.Emb.id I.toInterval, 1, one_pos, fun _ _ => rfl⟩
  have hb : ¬ b.IsPreserving := by
    show ¬ (!I.positive) = I.positive
    cases I.positive <;> simp
  have hψ : IsOrientedHom True (φ ∘ₗ F.map b) :=
    hφ.comp (F.map_oriented b) (iff_of_true True.intro (iff_of_false hp hb))
  have hz : F.map b (F.map I.flip z) = z := by
    rw [← F.map_comp]
    exact F.map_id I z
  rw [← hz]
  refine key hψ (fun x => ?_) (fun y => ?_) _
  · show (φ (F.map b (π.embLeft _ x))).1 ∈ R
    rw [π.map_embLeft]
    exact hl _
  · show (φ (F.map b (π.embRight _ y))).1 ∈ R
    rw [π.map_embRight]
    exact hr _

/-- An algebra that holds what an embedding makes of the two factors holds its image. -/
theorem map_mem (f : BiInterval.Emb I K) (R : VonNeumannAlgebra (F.alg K).space)
    (hl : ∀ x, (π.embLeft K (D.map f x)).1 ∈ R) (hr : ∀ y, (π.embRight K (D'.map f y)).1 ∈ R)
    (z : (F.alg I).Elements) : (F.map f z).1 ∈ R :=
  π.apply_mem (F.map_oriented f) R (fun x => by rw [π.map_embLeft]; exact hl x)
    (fun y => by rw [π.map_embRight]; exact hr y) z

/-- An algebra that holds what a white interval makes of the two factors holds its image. -/
theorem white_mem {L : Interval} (g : BiInterval.WhiteEmb L K)
    (R : VonNeumannAlgebra (F.alg K).space) (hl : ∀ x, (π.embLeft K (D.white g x)).1 ∈ R)
    (hr : ∀ y, (π.embRight K (D'.white g y)).1 ∈ R) (z : (P.alg L).Elements) :
    (F.white g z).1 ∈ R :=
  τ.apply_mem (F.white_oriented g) R
    (fun w x hw => by rw [π.eq_embLeft (π.white_left g w x hw)]; exact hl x)
    (fun w y hw => by rw [π.eq_embRight (π.white_right g w y hw)]; exact hr y) z

/-- An algebra that holds what a black interval makes of the two factors holds its image. -/
theorem black_mem {L : Interval} (g : BiInterval.BlackEmb L K)
    (R : VonNeumannAlgebra (F.alg K).space) (hl : ∀ x, (π.embLeft K (D.black g x)).1 ∈ R)
    (hr : ∀ y, (π.embRight K (D'.black g y)).1 ∈ R) (z : (Q.alg L).Elements) :
    (F.black g z).1 ∈ R :=
  σ.apply_mem (F.black_oriented g) R
    (fun w x hw => by rw [π.eq_embLeft (π.black_left g w x hw)]; exact hl x)
    (fun w y hw => by rw [π.eq_embRight (π.black_right g w y hw)]; exact hr y) z

section TwoMaps

variable {R S R₁ R₂ S₁ S₂ : VonNeumannAlgCat.{0}} {p q p₁ p₂ q₁ q₂ : Prop}
  {Φ : R.Elements →ₗ[ℂ] (F.alg K).Elements} {φ : R₁.Elements →ₗ[ℂ] (D.alg K).Elements}
  {φ' : R₂.Elements →ₗ[ℂ] (D'.alg K).Elements}
  {Ψ : S.Elements →ₗ[ℂ] (F.alg K).Elements} {ψ : S₁.Elements →ₗ[ℂ] (D.alg K).Elements}
  {ψ' : S₂.Elements →ₗ[ℂ] (D'.alg K).Elements}

/-- **Locality factor by factor.** -/
theorem commute_of_factors (hΦ : IsOrientedHom p Φ) (hψ : IsOrientedHom q₁ ψ)
    (hψ' : IsOrientedHom q₂ ψ')
    (hmΦ : ∀ U : VonNeumannAlgebra (F.alg K).space, (∀ x, (π.embLeft K (φ x)).1 ∈ U) →
      (∀ y, (π.embRight K (φ' y)).1 ∈ U) → ∀ z, (Φ z).1 ∈ U)
    (hmΨ : ∀ U : VonNeumannAlgebra (F.alg K).space, (∀ x, (π.embLeft K (ψ x)).1 ∈ U) →
      (∀ y, (π.embRight K (ψ' y)).1 ∈ U) → ∀ z, (Ψ z).1 ∈ U)
    (h₁ : ∀ a b, φ a * ψ b = ψ b * φ a) (h₂ : ∀ a b, φ' a * ψ' b = ψ' b * φ' a)
    (z : R.Elements) (w : S.Elements) : Φ z * Ψ w = Ψ w * Φ z := by
  have hlr : ∀ a b, π.embLeft K a * π.embRight K b = π.embRight K b * π.embLeft K a :=
    fun a b => by
    have h : leftFactor (D'.alg K).alg a * rightFactor (D.alg K).alg b =
        rightFactor (D.alg K).alg b * leftFactor (D'.alg K).alg a :=
      Subtype.ext (HilbertTensor.ext fun ξ η => by
        show leftAmp a.1 (rightAmp b.1 (tensorVector ξ η)) =
          rightAmp b.1 (leftAmp a.1 (tensorVector ξ η))
        simp)
    have hm : ∀ c d, π.inverse K (c * d) = π.inverse K c * π.inverse K d :=
      _root_.map_mul (π.inverse K).toStarAlgHom
    exact (hm (leftFactor _ a) (rightFactor _ b)).symm.trans
      ((congrArg (π.inverse K) h).trans (hm (rightFactor _ b) (leftFactor _ a)))
  let G : Set ((F.alg K).space →L[ℂ] (F.alg K).space) :=
    Set.range (fun b => (π.embLeft K (ψ b)).1) ∪ Set.range fun b => (π.embRight K (ψ' b)).1
  have hG : ∀ g ∈ G, star g ∈ G := by
    rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · refine Or.inl ⟨star b, ?_⟩
      show (π.embLeft K (ψ (star b))).1 = star (π.embLeft K (ψ b)).1
      rw [hψ.map_star]
      exact congrArg Subtype.val (StarHomClass.map_star (π.embLeft K).toStarAlgHom _)
    · refine Or.inr ⟨star b, ?_⟩
      show (π.embRight K (ψ' (star b))).1 = star (π.embRight K (ψ' b)).1
      rw [hψ'.map_star]
      exact congrArg Subtype.val (StarHomClass.map_star (π.embRight K).toStarAlgHom _)
  have hΦG : ∀ v, ∀ g ∈ G, g * (Φ v).1 = (Φ v).1 * g := fun v =>
    (mem_ofCommutant_of_star_mem hG).1 <| hmΦ (ofCommutant G)
      (fun a => (mem_ofCommutant_of_star_mem hG).2 (by
        rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
        · exact congrArg Subtype.val ((_root_.map_mul (π.embLeft K).toStarAlgHom _ _).symm.trans
            ((congrArg (π.embLeft K) (h₁ a b).symm).trans
              (_root_.map_mul (π.embLeft K).toStarAlgHom _ _)))
        · exact (congrArg Subtype.val (hlr (φ a) (ψ' b))).symm))
      (fun a => (mem_ofCommutant_of_star_mem hG).2 (by
        rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
        · exact congrArg Subtype.val (hlr (ψ b) (φ' a))
        · exact congrArg Subtype.val ((_root_.map_mul (π.embRight K).toStarAlgHom _ _).symm.trans
            ((congrArg (π.embRight K) (h₂ a b).symm).trans
              (_root_.map_mul (π.embRight K).toStarAlgHom _ _))))) v
  have hS : ∀ s ∈ Set.range fun v => (Φ v).1, star s ∈ Set.range fun v => (Φ v).1 := by
    rintro _ ⟨v, rfl⟩
    exact ⟨star v, congrArg Subtype.val (hΦ.map_star v)⟩
  exact Subtype.ext <| (mem_ofCommutant_of_star_mem hS).1 (hmΨ (ofCommutant _)
    (fun b => (mem_ofCommutant_of_star_mem hS).2 (by
      rintro _ ⟨v, rfl⟩
      exact (hΦG v _ (Or.inl ⟨b, rfl⟩)).symm))
    (fun b => (mem_ofCommutant_of_star_mem hS).2 (by
      rintro _ ⟨v, rfl⟩
      exact (hΦG v _ (Or.inr ⟨b, rfl⟩)).symm)) w) _ ⟨z, rfl⟩

/-- **Strong additivity factor by factor.** -/
theorem isGeneratedBy_of_factors (hΦl : ∀ a, ∃ z, Φ z = π.embLeft K (φ a))
    (hΦr : ∀ a, ∃ z, Φ z = π.embRight K (φ' a)) (hΨl : ∀ b, ∃ z, Ψ z = π.embLeft K (ψ b))
    (hΨr : ∀ b, ∃ z, Ψ z = π.embRight K (ψ' b))
    (h₁ : (D.alg K).alg.IsGeneratedBy
      (Set.range (fun a => (φ a).1) ∪ Set.range fun b => (ψ b).1))
    (h₂ : (D'.alg K).alg.IsGeneratedBy
      (Set.range (fun a => (φ' a).1) ∪ Set.range fun b => (ψ' b).1)) :
    (F.alg K).alg.IsGeneratedBy
      (Set.range (fun z => (Φ z).1) ∪ Set.range fun w => (Ψ w).1) := by
  refine ⟨Set.union_subset (Set.range_subset_iff.2 fun x => (Φ x).2)
    (Set.range_subset_iff.2 fun y => (Ψ y).2), fun U hU z hz => ?_⟩
  refine π.apply_mem (isOrientedHom_homLinear (NormalStarAlgHom.id (F.alg K).alg)) U
    (fun a => ?_) (fun b => ?_) ⟨z, hz⟩
  · refine IsNormalMap.apply_mem_of_generators (h₁.2 (subset_generated _)) (π.embLeft K).rep
      (π.embLeft K).isNormal U ?_ a
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · obtain ⟨u, hu⟩ := hΦl v
      exact ⟨φ v, rfl, hU (Or.inl ⟨u, congrArg Subtype.val hu⟩)⟩
    · obtain ⟨u, hu⟩ := hΨl v
      exact ⟨ψ v, rfl, hU (Or.inr ⟨u, congrArg Subtype.val hu⟩)⟩
  · refine IsNormalMap.apply_mem_of_generators (h₂.2 (subset_generated _)) (π.embRight K).rep
      (π.embRight K).isNormal U ?_ b
    rintro _ (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · obtain ⟨u, hu⟩ := hΦr v
      exact ⟨φ' v, rfl, hU (Or.inl ⟨u, congrArg Subtype.val hu⟩)⟩
    · obtain ⟨u, hu⟩ := hΨr v
      exact ⟨ψ' v, rfl, hU (Or.inr ⟨u, congrArg Subtype.val hu⟩)⟩

end TwoMaps

include π in
/-- **The tensor product of two defects is a defect.** Separability of the two factors serves the
standard forms of the tensor products. -/
theorem isDefect (hD : D.IsDefect) (hD' : D'.IsDefect)
    (hsD : ∀ I, TopologicalSpace.SeparableSpace (D.alg I).space)
    (hsD' : ∀ I, TopologicalSpace.SeparableSpace (D'.alg I).space) : F.IsDefect where
  locality_white f g hd x y := π.commute_of_factors (F.map_oriented f) (D.white_oriented g)
    (D'.white_oriented g) (π.map_mem f) (π.white_mem g) (hD.locality_white f g hd)
    (hD'.locality_white f g hd) x y
  locality_black f g hd x y := π.commute_of_factors (F.map_oriented f) (D.black_oriented g)
    (D'.black_oriented g) (π.map_mem f) (π.black_mem g) (hD.locality_black f g hd)
    (hD'.locality_black f g hd) x y
  locality_white_white f g hd x y := π.commute_of_factors (F.white_oriented f)
    (D.white_oriented g) (D'.white_oriented g) (π.white_mem f) (π.white_mem g)
    (hD.locality_white_white f g hd) (hD'.locality_white_white f g hd) x y
  locality_black_black f g hd x y := π.commute_of_factors (F.black_oriented f)
    (D.black_oriented g) (D'.black_oriented g) (π.black_mem f) (π.black_mem g)
    (hD.locality_black_black f g hd) (hD'.locality_black_black f g hd) x y
  locality_white_black f g x y := π.commute_of_factors (F.white_oriented f)
    (D.black_oriented g) (D'.black_oriented g) (π.white_mem f) (π.black_mem g)
    (hD.locality_white_black f g) (hD'.locality_white_black f g) x y
  additivity f g hcov := π.isGeneratedBy_of_factors (fun a => ⟨_, π.map_embLeft f a⟩)
    (fun a => ⟨_, π.map_embRight f a⟩) (fun b => ⟨_, π.map_embLeft g b⟩)
    (fun b => ⟨_, π.map_embRight g b⟩) (hD.additivity f g hcov) (hD'.additivity f g hcov)
  additivity_white f g hcov := π.isGeneratedBy_of_factors (fun a => ⟨_, π.map_embLeft f a⟩)
    (fun a => ⟨_, π.map_embRight f a⟩) (π.exists_white_embLeft g) (π.exists_white_embRight g)
    (hD.additivity_white f g hcov) (hD'.additivity_white f g hcov)
  additivity_black f g hcov := π.isGeneratedBy_of_factors (fun a => ⟨_, π.map_embLeft f a⟩)
    (fun a => ⟨_, π.map_embRight f a⟩) (π.exists_black_embLeft g) (π.exists_black_embRight g)
    (hD.additivity_black f g hcov) (hD'.additivity_black f g hcov)
  vacuumSectorLo I m h h' hp := by
    have := hsD I
    have := hsD' I
    have hpres : (I.initialWhite h h').IsPreserving := iff_of_true (fun _ _ hab => hab) hp
    refine FieldTheoryResults.ConformalNets.extendsToDouble_of_tensor τ (π.iso I) (π.bijective I) _ _
      (fun _ _ hab => hab) ?_ _ _ ⟨(F.white_oriented _).map_one, (F.white_oriented _).map_star,
        fun _ => (F.white_oriented _).map_mul hpres, fun h => absurd True.intro h,
        (F.white_oriented _).normal⟩
      (π.white_left _) (π.white_right _) (hD.vacuumSectorLo I h h' hp)
      (hD'.vacuumSectorLo I h h' hp)
    intro hpr
    have := hpr (Interval.Emb.lo_lt_hi (I.toInterval.initial h))
    change 2 * I.lo - I.lo < 2 * I.lo - m at this
    linarith
  vacuumSectorHi I m h h' hp := by
    have := hsD I
    have := hsD' I
    have hpres : (I.finalBlack h h').IsPreserving := iff_of_true (fun _ _ hab => hab) hp
    refine FieldTheoryResults.ConformalNets.extendsToDouble_of_tensor σ (π.iso I) (π.bijective I) _ _
      (fun _ _ hab => hab) ?_ _ _ ⟨(F.black_oriented _).map_one, (F.black_oriented _).map_star,
        fun _ => (F.black_oriented _).map_mul hpres, fun h => absurd True.intro h,
        (F.black_oriented _).normal⟩
      (π.black_left _) (π.black_right _) (hD.vacuumSectorHi I h h' hp)
      (hD'.vacuumSectorHi I h h' hp)
    intro hpr
    have := hpr (Interval.Emb.lo_lt_hi (I.toInterval.final h'))
    change 2 * I.hi - m < 2 * I.hi - I.hi at this
    linarith

end ConformalNet.BicolouredNet.TensorProduct
