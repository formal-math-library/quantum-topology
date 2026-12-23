import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion
import Canon.Lemmas.FurtherTheory.DefectTQFT.DatumStates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique

/-!
# The orbifold datum of a spherical fusion category and the F-matrix

The two points of the orbifold datum of a spherical fusion category are the maps `α` and `ᾱ` that
Carqueville, Runkel and Schaumann write with the F-matrix of the category.

## Main definitions

* `DefectTQFT.IsPointMap`: a point of the labels is a linear map.

## Main results

* `DefectTQFT.HasEulerWeights.existsUnique_fMatrix`: there is one and only one F-matrix in given
  bases of the spaces of morphisms `S i ⊗ S j ⟶ S l`.
* `DefectTQFT.IsSphericalOrbifoldDatum.apply_eq_fMatrix`: the maps `α` and `ᾱ`.
-/

open CategoryTheory MonoidalCategory StateSum DefectTQFT Ribbonisation
open FurtherTheory FurtherTheory.AssociatorBlocks FurtherTheory.PointWeights
open FurtherTheory.StateValues
open scoped TensorProduct

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C]

section Basis

variable {J : Type*} [Fintype J] {S : J → C} {n m : J → ℕ} {X Z : C} (T : C ⥤ C) [T.Additive]
  [T.Linear k]

/-- Let `S` be a splitting family, `b d` a basis of the morphisms from `X` to `S d` and `c d` one of
those from the image of `S d` under a linear functor to `Z`.  The composites of the images of the
former with the latter are a basis of the morphisms from the image of `X` to `Z`. -/
theorem existsUnique_eq_sum_map_comp (hC : IsNonDegenerate C) (hS : IsSplittingFamily k S)
    (b : ∀ d, Module.Basis (Fin (n d)) k (X ⟶ S d))
    (c : ∀ d, Module.Basis (Fin (m d)) k (T.obj (S d) ⟶ Z)) (f : T.obj X ⟶ Z) :
    ∃! F : ∀ d, Fin (m d) → Fin (n d) → k,
      f = ∑ d, ∑ i, ∑ j, F d i j • (T.map (b d j) ≫ c d i) := by
  classical
  have hex : ∃ F : ∀ d, Fin (m d) → Fin (n d) → k,
      f = ∑ d, ∑ i, ∑ j, F d i j • (T.map (b d j) ≫ c d i) := by
    obtain ⟨l, a, ha⟩ := hS.exists_sum_comp_eq_id X
    have hf : f = ∑ t, T.map (a t).2.1 ≫ T.map (a t).2.2 ≫ f := by
      simp only [← Category.assoc, ← T.map_comp, ← Preadditive.sum_comp, ← T.map_sum, ha,
        T.map_id, Category.id_comp]
    rw [hf]
    refine Finset.sum_induction _ (fun f => ∃ F : ∀ d, Fin (m d) → Fin (n d) → k,
      f = ∑ d, ∑ i, ∑ j, F d i j • (T.map (b d j) ≫ c d i)) ?_ ⟨0, by simp⟩ fun t _ => ?_
    · rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
      exact ⟨F + G, by simp [add_smul, Finset.sum_add_distrib]⟩
    · obtain ⟨d₀, p, q⟩ := a t
      refine ⟨Pi.single d₀ fun i j => (b d₀).repr p j * (c d₀).repr (T.map q ≫ f) i, ?_⟩
      rw [Finset.sum_eq_single d₀ (fun d _ hd => by simp [Pi.single_eq_of_ne hd])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
      conv_lhs => rw [← (b d₀).sum_repr p, ← (c d₀).sum_repr (T.map q ≫ f)]
      simp only [T.map_sum, T.map_smul, Preadditive.sum_comp, Preadditive.comp_sum,
        Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul, mul_comm]
  obtain ⟨F, hF⟩ := hex
  refine ⟨F, hF, fun G hG => ?_⟩
  choose b' hb' using fun d => exists_isTraceDual hC (b d)
  -- the coefficients of a morphism
  have key (H : ∀ d, Fin (m d) → Fin (n d) → k) (d i j)
      (hH : f = ∑ d, ∑ i, ∑ j, H d i j • (T.map (b d j) ≫ c d i)) :
      H d i j = sphericalTrace k (S d) (𝟙 (S d)) * (c d).repr (T.map (b' d j) ≫ f) i := by
    have h1 (j₁) : ∃ r : k, b' d j ≫ b d j₁ = r • 𝟙 (S d) ∧
        sphericalTrace k (S d) (𝟙 (S d)) * r = if j₁ = j then 1 else 0 := by
      obtain ⟨r, hr⟩ := hS.exists_smul_id_eq d (b' d j ≫ b d j₁)
      refine ⟨r, hr.symm, ?_⟩
      rw [← hb' d j₁ j, sphericalTrace_comp_comm, ← hr, map_smul, smul_eq_mul, mul_comm]
    choose r hr hr' using h1
    have h2 : T.map (b' d j) ≫ f = ∑ i, (∑ j₁, H d i j₁ * r j₁) • c d i := by
      rw [hH]
      simp only [Preadditive.comp_sum, Linear.comp_smul, ← Category.assoc, ← T.map_comp]
      rw [Finset.sum_eq_single d (fun d₁ _ hd => by simp [hS.eq_zero_of_ne hd.symm (b' d j ≫ _)])
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [hr, T.map_smul, T.map_id, Linear.smul_comp, Category.id_comp, smul_smul]
    rw [h2, map_sum, Finsupp.finsetSum_apply]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.mul_sum]
    refine ((Finset.sum_eq_single j (fun j₁ _ hj => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_).symm
    · rw [mul_left_comm, hr', if_neg hj, mul_zero]
    · rw [mul_left_comm, hr', if_pos rfl, mul_one]
  exact funext fun d => funext fun i => funext fun j => (key G d i j hG).trans (key F d i j hF).symm

end Basis

variable {N : ℕ} {S : Fin N → C} {hS : ∀ i, IsSimpleObject k (S i)} {n : Fin N → Fin N → Fin N → ℕ}
  (B : ∀ i j l, Module.Basis (Fin (n i j l)) k (S i ⊗ S j ⟶ S l))

section Maps

variable {ψ : Fin N → kˣ} {φ : kˣ}

theorem HasEulerWeights.isNonDegenerate [IsAlgClosed k] (h : HasEulerWeights S ψ φ) :
    IsNonDegenerate C :=
  letI := h.1
  (TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical k (C := C)).1.2.1

/-- **There is one and only one F-matrix** `F` in given bases `B i j l` of the spaces
`Hom(S i ⊗ S j, S l)`, and one and only one inverse `F'`: they write the composites of basis vectors
`lam ∘ (1 ⊗ mu)` and `lam' ∘ (mu' ⊗ 1)` by each other (Carqueville, Runkel and Schaumann, p. 60). -/
theorem HasEulerWeights.existsUnique_fMatrix [IsAlgClosed k] (h : HasEulerWeights S ψ φ) :
    (∃! F : ∀ a b c d j l,
        Fin (n a c l) → Fin (n b j c) → Fin (n d j l) → Fin (n a b d) → k,
      ∀ a b c j l (lam : Fin (n a c l)) (mu : Fin (n b j c)),
        (α_ (S a) (S b) (S j)).hom ≫ S a ◁ B b j c mu ≫ B a c l lam =
          ∑ d, ∑ lam', ∑ mu', F a b c d j l lam mu lam' mu' •
            (B a b d mu' ▷ S j ≫ B d j l lam')) ∧
    ∃! F' : ∀ a b c d j l,
        Fin (n d j l) → Fin (n a b d) → Fin (n a c l) → Fin (n b j c) → k,
      ∀ a b d j l (lam' : Fin (n d j l)) (mu' : Fin (n a b d)),
        (α_ (S a) (S b) (S j)).inv ≫ B a b d mu' ▷ S j ≫ B d j l lam' =
          ∑ c, ∑ lam, ∑ mu, F' a b c d j l lam' mu' lam mu •
            (S a ◁ B b j c mu ≫ B a c l lam) := by
  have hC := h.isNonDegenerate
  have hS : IsSplittingFamily k S :=
    letI := h.1
    (TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical k (C := C)).1.isSplittingFamily
      (fun i => (h.2.2.1 _).2 ⟨i, ⟨Iso.refl _⟩⟩) h.2.1 fun X hX => (h.2.2.1 X).1 hX
  choose F hF hF' using fun a b j l (f : (S a ⊗ S b) ⊗ S j ⟶ S l) =>
    existsUnique_eq_sum_map_comp (tensorRight (S j)) hC hS (fun d => B a b d) (fun d => B d j l) f
  choose G hG hG' using fun a b j l (f : S a ⊗ S b ⊗ S j ⟶ S l) =>
    existsUnique_eq_sum_map_comp (tensorLeft (S a)) hC hS (fun c => B b j c) (fun c => B a c l) f
  refine ⟨⟨fun a b c d j l lam mu lam' mu' => F a b j l
      ((α_ (S a) (S b) (S j)).hom ≫ S a ◁ B b j c mu ≫ B a c l lam) d lam' mu',
    fun a b c j l lam mu => hF _ _ _ _ _, fun H h => ?_⟩,
    ⟨fun a b c d j l lam' mu' lam mu => G a b j l
      ((α_ (S a) (S b) (S j)).inv ≫ B a b d mu' ▷ S j ≫ B d j l lam') c lam mu,
    fun a b d j l lam' mu' => hG _ _ _ _ _, fun H h => ?_⟩⟩
  · funext a b c d j l lam mu lam' mu'
    exact congrFun (congrFun (congrFun
      (hF' a b j l _ (fun d lam' mu' => H a b c d j l lam mu lam' mu') (h a b c j l lam mu)) d)
      lam') mu'
  · funext a b c d j l lam' mu' lam mu
    exact congrFun (congrFun (congrFun
      (hG' a b j l _ (fun c lam mu => H a b c d j l lam' mu' lam mu) (h a b d j l lam' mu')) c)
      lam) mu

variable (S) in
/-- The labels `A` have the weights `ψ` and `φ`, and their point of sign `ε` is the linear map `F`.
On vectors `v` and `v'` and covectors `w` and `w'` its state has the value of `w ⊗ w'` at
`F (v ⊗ v')`, and functions `g i` on the three sheets act on all of them. -/
def IsPointMap (A : OrbifoldLabels (trivialRTData k)) (ψ : Fin N → kˣ) (φ : kˣ) (ε : ℤˣ)
    (F : Module.End k ((TriangleColour k S → k) ⊗[k] (TriangleColour k S → k))) : Prop :=
  (A.label 1 : SurfaceLabel k) = sphericalSurface ψ φ ∧
  ∃ (x : PointDefect k) (T : DefectObj (eulerRTData k)) (hT : .mk T.complex = x.sphere),
    ((if ε = 1 then A.pos else A.neg) : SignedPointDefect k).1 ε = x ∧
    T.complex = signedSphere S ψ φ ε ∧
    ∀ μ g v v' w w', stateValue S ψ φ μ (x.state T hT μ) g v v' w w' =
      TensorProduct.dualDistrib k _ _ ((w ∘ₗ sheetAct S ψ φ g) ⊗ₜ (w' ∘ₗ sheetAct S ψ φ g))
        (F (sheetAct S ψ φ g v ⊗ₜ sheetAct S ψ φ g v'))

theorem sphericalSurface_inj {ψ ψ' : Fin N → kˣ} {φ φ' : kˣ}
    (h : sphericalSurface ψ φ = sphericalSurface ψ' φ') : ψ = ψ' ∧ φ = φ' := by
  injection h with _ e₁ e₂ _
  exact ⟨funext fun i => Units.ext (congrFun (congrArg
    (fun u => ((u : Subalgebra.center k (Fin N → k)) : Fin N → k)) (congrArg Units.val e₁)) i), e₂⟩

variable {A : OrbifoldLabels (trivialRTData k)}

/-- The values of the map of a point of the datum are those of its state. -/
theorem IsPointMap.eq_stateValue (h : IsSphericalOrbifoldDatum S hS A) {ε : ℤˣ}
    {F : Module.End k ((TriangleColour k S → k) ⊗[k] (TriangleColour k S → k))}
    (hF : IsPointMap S A ψ φ ε F) : HasEulerWeights S ψ φ ∧
      ∃ μ : EndFraming (signedSphere S ψ φ ε), ∀ v v' w w',
        TensorProduct.dualDistrib k _ _ (w ⊗ₜ w') (F (v ⊗ₜ v')) =
          stateValue S ψ φ μ (sphericalPointState S hS ψ φ ε μ) 1 v v' w w' := by
  obtain ⟨ψ', φ', p, hw, rfl, hp⟩ := h
  obtain ⟨hA, x, ⟨K, hK⟩, hT, hx, hc, hs⟩ := hF
  obtain ⟨rfl, rfl⟩ := sphericalSurface_inj hA
  obtain ⟨⟨⟨K', hK'⟩, hT', hc', hs'⟩, -⟩ := hp ε
  obtain rfl : K = signedSphere S ψ' φ' ε := hc
  obtain rfl : K' = signedSphere S ψ' φ' ε := hc'
  obtain rfl : (p ε).1 ε = x := by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> exact hx
  obtain ⟨μ⟩ := EulerRT.nonempty_endFraming ⟨_, hK⟩
  refine ⟨hw, μ, fun v v' w w' => ?_⟩
  have h := hs μ 1 v v' w w'
  rw [sheetAct_one, funext (hs' μ)] at h
  exact h.symm

variable {B}

/-- **The points of the orbifold datum are the maps `α` and `ᾱ` of the source** (Carqueville, Runkel
and Schaumann, p. 69), in bases of the spaces `Hom(S i ⊗ S j, S l)`, with the F-matrix `F` and its
inverse `F'` there: `α` sends `lam ⊗ mu` to the sum of the `lam' ⊗ mu'` with the coefficients
`d_d⁻¹ F`, and `ᾱ` sends `lam' ⊗ mu'` to that of the `lam ⊗ mu` with the coefficients `d_c⁻¹ F⁻¹`;
both are zero on vectors without a common inner edge.  As labels of the Euler-completed theory they
come with the weights of the ball around the point, `φ` for each of its four regions and `ψ` for
each of its six surfaces.  The map of a point has the pairs `lam' ⊗ mu'` in the other order. -/
theorem IsSphericalOrbifoldDatum.apply_eq_fMatrix [IsAlgClosed k]
    (h : IsSphericalOrbifoldDatum S hS A)
    {α α' : Module.End k ((TriangleColour k S → k) ⊗[k] (TriangleColour k S → k))}
    (hα : IsPointMap S A ψ φ 1 α) (hα' : IsPointMap S A ψ φ (-1) α')
    {F : ∀ {a b c d j l}, Fin (n a c l) → Fin (n b j c) → Fin (n d j l) → Fin (n a b d) → k}
    (hF : ∀ {a b c j l} (lam : Fin (n a c l)) (mu : Fin (n b j c)),
      (α_ (S a) (S b) (S j)).hom ≫ S a ◁ B b j c mu ≫ B a c l lam =
        ∑ d, ∑ lam', ∑ mu', F lam mu lam' mu' • (B a b d mu' ▷ S j ≫ B d j l lam'))
    {F' : ∀ {a b c d j l}, Fin (n d j l) → Fin (n a b d) → Fin (n a c l) → Fin (n b j c) → k}
    (hF' : ∀ {a b d j l} (lam' : Fin (n d j l)) (mu' : Fin (n a b d)),
      (α_ (S a) (S b) (S j)).inv ≫ B a b d mu' ▷ S j ≫ B d j l lam' =
        ∑ c, ∑ lam, ∑ mu, F' lam' mu' lam mu • (S a ◁ B b j c mu ≫ B a c l lam)) :
    (∀ {a b c j l} (lam : Fin (n a c l)) (mu : Fin (n b j c)),
      TensorProduct.comm k _ _ (α (homVec (B a c l lam) ⊗ₜ homVec (B b j c mu))) =
        ∑ d, ∑ lam', ∑ mu', (φ ^ 4 * (ψ a * ψ b * ψ c * ψ d * ψ j * ψ l) : k) •
          ((PivotalCategoryB.scalarDim k (S d))⁻¹ * F lam mu lam' mu') •
            homVec (B d j l lam') ⊗ₜ homVec (B a b d mu')) ∧
    (∀ {a b d j l} (lam' : Fin (n d j l)) (mu' : Fin (n a b d)),
      α' (TensorProduct.comm k _ _ (homVec (B d j l lam') ⊗ₜ homVec (B a b d mu'))) =
        ∑ c, ∑ lam, ∑ mu, (φ ^ 4 * (ψ a * ψ b * ψ c * ψ d * ψ j * ψ l) : k) •
          ((PivotalCategoryB.scalarDim k (S c))⁻¹ * F' lam' mu' lam mu) •
            homVec (B a c l lam) ⊗ₜ homVec (B b j c mu)) ∧
    (∀ {a b c c' j l}, c ≠ c' → ∀ (lam : Fin (n a c l)) (mu : Fin (n b j c')),
      α (homVec (B a c l lam) ⊗ₜ homVec (B b j c' mu)) = 0) ∧
    ∀ {a b d d' j l}, d ≠ d' → ∀ (lam' : Fin (n d j l)) (mu' : Fin (n a b d')),
      α' (TensorProduct.comm k _ _ (homVec (B d j l lam') ⊗ₜ homVec (B a b d' mu'))) = 0 := by
  obtain ⟨hw, μ, hs⟩ := hα.eq_stateValue h
  obtain ⟨-, μ', hs'⟩ := hα'.eq_stateValue h
  have hC := hw.isNonDegenerate
  refine ⟨fun {a b c j l} lam mu => (LinearEquiv.eq_symm_apply _).1 <|
      eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans ?_,
    fun {a b d j l} lam' mu' => eq_of_dualDistrib fun w w' => (hs' _ _ _ _).trans ?_,
    fun hc lam mu => eq_of_dualDistrib fun w w' => (hs _ _ _ _).trans
      ((stateValue_one_eq_zero hC rfl μ _ _ w w' hc).trans (map_zero _).symm),
    fun hd lam' mu' => eq_of_dualDistrib fun w w' => (hs' _ _ _ _).trans
      ((stateValue_neg_one_eq_zero hC rfl μ' _ _ w w' hd).trans (map_zero _).symm)⟩
  · refine (stateValue_one_homVec hC rfl μ _ w w' hw.2.1 _
      (ι := Σ d, Fin (n d j l) × Fin (n a b d)) (fun x => x.1)
      (fun x => F lam mu x.2.1 x.2.2 • B a b x.1 x.2.2) (fun x => B x.1 j l x.2.1) ?_).trans ?_
    · rw [hF lam mu, Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
    · rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, homVec_smul, map_sum, map_smul, smul_eq_mul,
        TensorProduct.comm_symm, TensorProduct.comm_tmul, TensorProduct.dualDistrib_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring
  · refine (stateValue_neg_one_homVec hC rfl μ' _ w w' hw.2.1 _
      (ι := Σ c, Fin (n a c l) × Fin (n b j c)) (fun x => x.1)
      (fun x => F' lam' mu' x.2.1 x.2.2 • B b j x.1 x.2.2) (fun x => B a x.1 l x.2.1) ?_).trans ?_
    · rw [hF' lam' mu', Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    · rw [Fintype.sum_sigma]
      simp only [Fintype.sum_prod_type, homVec_smul, map_sum, map_smul, smul_eq_mul,
        TensorProduct.dualDistrib_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun y _ => by ring

end Maps

end DefectTQFT
