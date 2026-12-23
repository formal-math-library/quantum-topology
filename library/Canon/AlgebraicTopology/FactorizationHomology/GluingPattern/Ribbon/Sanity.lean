import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Ribbon
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.Basic
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern

noncomputable section

open Real
open scoped Manifold

namespace RibbonSanity

/-- `0 < 1`, for the manifold structure on `[0, 1]`. -/
instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

open Set in
/-- The two ends of `X × [0, 1]`, for `X` connected and nonempty, are two components. -/
theorem card_components_prod_ends (X : Type*) [TopologicalSpace X] [ConnectedSpace X] :
    Nat.card (ConnectedComponents
      ((univ : Set X) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1)))) = 2 := by
  set S := (univ : Set X) ×ˢ ({⊥, ⊤} : Set (Icc (0 : ℝ) 1))
  have hsame : ∀ p q : S, p.1.2 = q.1.2 →
      ConnectedComponents.mk p = ConnectedComponents.mk q := by
    intro p q h
    let g : X → S := fun x => ⟨(x, p.1.2), mem_univ _, p.2.2⟩
    have hg : Continuous g := (continuous_id.prodMk continuous_const).subtype_mk _
    have hc : IsPreconnected (range g) := isPreconnected_range hg
    have hp : p ∈ range g := ⟨p.1.1, rfl⟩
    have hq : q ∈ range g := ⟨q.1.1, Subtype.ext (Prod.ext rfl h)⟩
    exact ConnectedComponents.coe_eq_coe'.2
      (hc.subset_connectedComponent hq hp)
  have hne : (⊥ : Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by simpa using congrArg Subtype.val h
  have hclopen : IsClopen {p : S | p.1.2 = ⊥} := by
    have hc : {p : S | p.1.2 = ⊥} = {p : S | p.1.2 = ⊤}ᶜ := by
      ext p
      obtain h | h : p.1.2 = ⊥ ∨ p.1.2 = ⊤ := p.2.2 <;> simp [h, hne, hne.symm]
    refine ⟨isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const, ?_⟩
    rw [hc]
    exact (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).isOpen_compl
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let a : S := ⟨(x₀, ⊥), mem_univ _, Or.inl rfl⟩
  let b : S := ⟨(x₀, ⊤), mem_univ _, Or.inr rfl⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨ConnectedComponents.mk a, ConnectedComponents.mk b, ?_, ?_⟩
  · intro h
    have hb := hclopen.connectedComponent_subset (x := a) rfl
      (ConnectedComponents.coe_eq_coe'.1 h.symm)
    exact hne (hb : (⊤ : Icc (0 : ℝ) 1) = ⊥).symm
  · refine eq_univ_of_forall fun c => ?_
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases p.2.2 with h | h
    · exact Or.inl (hsame p a h)
    · exact Or.inr (hsame p b h)

/-- The annulus `S¹ × [0, 1]`, charted as Mathlib's product manifold, has
two boundary circles. -/
theorem annulus_boundary_components :
    Nat.card (ConnectedComponents
      (((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Set.Icc (0 : ℝ) 1))) = 2 := by
  rw [boundary_product]
  exact card_components_prod_ends Circle

/-- `d(S¹ × I) = 1`: the annulus, charted as Mathlib's product manifold, has two boundary circles
(`annulus_boundary_components`) but counts one. -/
theorem reducedBoundaryCount_annulus :
    reducedBoundaryCount ((𝓡 1).prod (𝓡∂ 1)) (Circle × Set.Icc (0 : ℝ) 1) = 1 :=
  if_pos ⟨Homeomorph.refl _⟩

/-- `d(ℝ × I) = 2`: the strip, a surface with boundary not homeomorphic to the annulus (it is not
compact), has its two boundary lines. -/
theorem reducedBoundaryCount_strip :
    reducedBoundaryCount (𝓘(ℝ, ℝ).prod (𝓡∂ 1)) (ℝ × Set.Icc (0 : ℝ) 1) = 2 := by
  have h : ¬ Nonempty ((ℝ × Set.Icc (0 : ℝ) 1) ≃ₜ Circle × unitInterval) := fun ⟨e⟩ =>
    not_compactSpace_iff.2 (inferInstance : NoncompactSpace (ℝ × Set.Icc (0 : ℝ) 1))
      e.symm.compactSpace
  rw [reducedBoundaryCount, if_neg h, boundary_product]
  exact card_components_prod_ends ℝ

/-- `d(ℝ²) = 0`: the plane has no boundary. -/
theorem reducedBoundaryCount_plane :
    reducedBoundaryCount 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) = 0 := by
  have h : ¬ Nonempty (EuclideanSpace ℝ (Fin 2) ≃ₜ Circle × unitInterval) := fun ⟨e⟩ =>
    not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 2)))
      e.symm.compactSpace
  simp only [reducedBoundaryCount, h, if_false]
  have : IsEmpty (ConnectedComponents
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).boundary (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨fun x => (ConnectedComponents.surjective_coe x).elim fun y _ => isEmptyElim y⟩
  exact Nat.card_of_isEmpty

/-- `(x, t) ↦ (e^{2πix}, t)` on the biangle. -/
def wrap : unitInterval × ℝ → Circle × ℝ :=
  Prod.map (fun x : unitInterval => Circle.exp (2 * π * x)) id

/-- `wrap` descends to the cylinder. -/
theorem wrap_rel : ∀ p q : unitInterval × ℝ, (p.1 : ℝ) = 0 ∧ (q.1 : ℝ) = 1 ∧ p.2 = q.2 →
    wrap p = wrap q := by
  rintro ⟨x, t⟩ ⟨y, s⟩ ⟨hx, hy, rfl⟩
  change (x : ℝ) = 0 at hx
  change (y : ℝ) = 1 at hy
  change (Circle.exp (2 * π * x), t) = (Circle.exp (2 * π * y), t)
  rw [hx, hy, mul_zero, mul_one, Circle.exp_zero, Circle.exp_two_pi]

/-- The quotient map of the biangle onto the cylinder. -/
def mk : unitInterval × ℝ → Biangle.Cylinder := Quot.mk _

/-- The map `C → S¹ × ℝ`. -/
def cyl : Biangle.Cylinder → Circle × ℝ := Quot.lift wrap wrap_rel

/-- The sides of the biangle are glued at equal heights only: `(0, 1)` and `(1, -1)` stay
distinct in `C` (so `C` is the cylinder, not the Möbius band). -/
theorem cylinder_seam_heights :
    mk ((⟨0, unitInterval.zero_mem⟩ : unitInterval), (1 : ℝ)) ≠
      mk ((⟨1, unitInterval.one_mem⟩ : unitInterval), (-1 : ℝ)) := by
  intro h
  have := congrArg (fun z => (cyl z).2) h
  change (1 : ℝ) = -1 at this
  norm_num at this

/-- The glued biangle is homeomorphic to `S¹ × ℝ`. -/
theorem cylinder_homeomorph : Nonempty (Biangle.Cylinder ≃ₜ Circle × ℝ) := by
  have hprop : IsProperMap wrap :=
    (Continuous.isProperMap (Circle.exp.continuous.comp
      (continuous_const.mul continuous_subtype_val))).prodMap isProperMap_id
  have hcont : Continuous cyl := continuous_quot_lift wrap_rel hprop.continuous
  have hclosed : IsClosedMap cyl := by
    intro C hC
    have hpre : IsClosed (mk ⁻¹' C) := hC.preimage (continuous_quot_mk : Continuous mk)
    have himg : cyl '' C = wrap '' (mk ⁻¹' C) := by
      ext z; constructor
      · rintro ⟨⟨p⟩, hp, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨mk p, hp, rfl⟩
    rw [himg]
    exact hprop.isClosedMap _ hpre
  have hsurj : Function.Surjective cyl := by
    rintro ⟨z, t⟩
    obtain ⟨s, hs, hsz⟩ : z ∈ Circle.exp '' Set.Icc 0 (0 + 2 * π) := by
      rw [Circle.periodic_exp.image_Icc two_pi_pos 0]; exact Circle.exp_surjective z
    rw [zero_add] at hs
    refine ⟨mk (⟨s / (2 * π), div_nonneg hs.1 two_pi_pos.le,
      (div_le_one two_pi_pos).2 hs.2⟩, t), ?_⟩
    show (Circle.exp (2 * π * (s / (2 * π))), t) = (z, t)
    rw [mul_div_cancel₀ s two_pi_pos.ne', hsz]
  have hinj : Function.Injective cyl := by
    rintro ⟨⟨x, t⟩⟩ ⟨⟨y, s⟩⟩ h
    change (Circle.exp (2 * π * x), t) = (Circle.exp (2 * π * y), s) at h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    obtain ⟨m, hm⟩ := AddCommGroup.modEq_iff_eq_add_zsmul.1 (Circle.exp_inj.1 h1)
    have hym : (y : ℝ) = x + m := mul_left_cancel₀ two_pi_pos.ne' (by
      rw [zsmul_eq_mul] at hm; linear_combination hm)
    have hx := unitInterval.nonneg x; have hx' := unitInterval.le_one x
    have hy := unitInterval.nonneg y; have hy' := unitInterval.le_one y
    have hm1 : m ≤ 1 := by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)
    have hm2 : -1 ≤ m := by exact_mod_cast (by linarith : (-1 : ℝ) ≤ m)
    rcases (by omega : m = -1 ∨ m = 0 ∨ m = 1) with rfl | rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one] at hym
      exact Eq.symm (Quot.sound ⟨show (y : ℝ) = 0 by linarith, show (x : ℝ) = 1 by linarith, rfl⟩)
    · simp only [Int.cast_zero, add_zero] at hym
      rw [Subtype.ext hym]
    · simp only [Int.cast_one] at hym
      exact Quot.sound ⟨show (x : ℝ) = 0 by linarith, show (y : ℝ) = 1 by linarith, rfl⟩
  exact ⟨(Equiv.ofBijective cyl ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont hclosed⟩

end RibbonSanity

namespace RibbonSanity

open CategoryTheory MonoidalCategory

/-- Definition 5.4: a gluing pattern of rank `n` is exactly a bijection
`{1, 1', …, n, n'} ≅ {1, …, 2n}` with `P(i) < P(i')` for every `i`, and the only gluing pattern
of rank `0` is the null pattern `D² : ∅ → ∅`.
Catalogue: qt-def-gluing-pattern. -/
theorem gluingPattern_agreement {n : ℕ} (f : Fin n ⊕ Fin n ≃ Fin (2 * n)) :
    ((∃ P : GluingPattern n, P.foot = f) ↔ ∀ i, f (.inl i) < f (.inr i)) ∧
      ∀ P : GluingPattern 0, P = GluingPattern.null := by
  refine ⟨⟨fun ⟨P, hP⟩ => hP ▸ P.lt, fun h => ⟨⟨f, h⟩, rfl⟩⟩, fun ⟨g, hg⟩ => ?_⟩
  simp only [GluingPattern.null, Surface.GluingPattern.mk.injEq]
  ext x
  rcases x with x | x <;> exact x.elim0

/-- Definition 5.6: `P ⊔ Q` keeps the positions of the handles of `P` and shifts those of `Q` by
`2n`: `i ↦ (P(i), P(i'))` for `i ≤ n`, `i ↦ (Q(i - n) + 2n, Q((i - n)') + 2n)` for `i > n`.
Catalogue: qt-def-disjoint-union-of-gluing-patterns. -/
theorem sum_agreement {n m : ℕ} (P : GluingPattern n) (Q : GluingPattern m) (i : Fin n)
    (j : Fin m) :
    ((P.sum Q).foot (.inl (Fin.castAdd m i)) : ℕ) = P.foot (.inl i) ∧
      ((P.sum Q).foot (.inr (Fin.castAdd m i)) : ℕ) = P.foot (.inr i) ∧
      ((P.sum Q).foot (.inl (Fin.natAdd n j)) : ℕ) = Q.foot (.inl j) + 2 * n ∧
      ((P.sum Q).foot (.inr (Fin.natAdd n j)) : ℕ) = Q.foot (.inr j) + 2 * n := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [GluingPattern.sum] <;> omega

/-- Definition 5.7 when `P(i) < P(j)` (the sign `+`; `crossing` reads the sign): `H_i, H_j` are
linked iff `P(i) < P(j) < P(i') < P(j')`, nested iff `P(i) < P(j) < P(j') < P(i')`, unlinked iff
`P(i) < P(i') < P(j) < P(j')`.
Catalogue: qt-def-linked-nested-and-unlinked-handles. -/
theorem handlePosition_agreement {n : ℕ} (P : GluingPattern n) (i j : Fin n)
    (h : P.foot (.inl i) < P.foot (.inl j)) :
    (P.handlePosition i j = GluingPattern.HandlePosition.linked ↔
        P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr i) ∧
          P.foot (.inr i) < P.foot (.inr j)) ∧
      (P.handlePosition i j = GluingPattern.HandlePosition.nested ↔
        P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr j) ∧
          P.foot (.inr j) < P.foot (.inr i)) ∧
      (P.handlePosition i j = GluingPattern.HandlePosition.unlinked ↔
        P.foot (.inl i) < P.foot (.inr i) ∧ P.foot (.inr i) < P.foot (.inl j) ∧
          P.foot (.inl j) < P.foot (.inr j)) := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  have d1 : P.foot (.inr i) ≠ P.foot (.inl j) := P.foot.injective.ne Sum.inr_ne_inl
  have d2 : P.foot (.inr i) ≠ P.foot (.inr j) :=
    P.foot.injective.ne fun e => hij (Sum.inr_injective e)
  have hi := P.lt i
  have hj := P.lt j
  simp only [GluingPattern.handlePosition, h, ↓reduceIte]
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h d1 d2 hi hj ⊢
  split_ifs <;> simp <;> omega

/-- Definition 5.7 when `P(j) < P(i)` (the sign `−`): `H_i, H_j` are linked iff
`P(j) < P(i) < P(j') < P(i')`, nested iff `P(j) < P(i) < P(i') < P(j')`, unlinked iff
`P(j) < P(j') < P(i) < P(i')`.
Catalogue: qt-def-linked-nested-and-unlinked-handles. -/
theorem handlePosition_agreement_neg {n : ℕ} (P : GluingPattern n) (i j : Fin n)
    (h : P.foot (.inl j) < P.foot (.inl i)) :
    (P.handlePosition i j = GluingPattern.HandlePosition.linked ↔
        P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr j) ∧
          P.foot (.inr j) < P.foot (.inr i)) ∧
      (P.handlePosition i j = GluingPattern.HandlePosition.nested ↔
        P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr i) ∧
          P.foot (.inr i) < P.foot (.inr j)) ∧
      (P.handlePosition i j = GluingPattern.HandlePosition.unlinked ↔
        P.foot (.inl j) < P.foot (.inr j) ∧ P.foot (.inr j) < P.foot (.inl i) ∧
          P.foot (.inl i) < P.foot (.inr i)) := by
  have hij : j ≠ i := by rintro rfl; exact lt_irrefl _ h
  have d1 : P.foot (.inr j) ≠ P.foot (.inl i) := P.foot.injective.ne Sum.inr_ne_inl
  have d2 : P.foot (.inr j) ≠ P.foot (.inr i) :=
    P.foot.injective.ne fun e => hij (Sum.inr_injective e)
  have hi := P.lt i
  have hj := P.lt j
  have hn : ¬ P.foot (.inl i) < P.foot (.inl j) := not_lt.2 h.le
  simp only [GluingPattern.handlePosition, hn, ↓reduceIte]
  simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at h d1 d2 hi hj ⊢
  split_ifs <;> simp <;> omega

/-- Equation (5.1): `Ann = (P(1), P(1')) = (1, 2)` and
`T² ∖ D² = (P(1), P(1'), P(2), P(2')) = (1, 3, 2, 4)`.
Catalogue: qt-not-basic-gluing-patterns-annulus-punctured-torus-and-the-null-p. -/
theorem annulus_agreement :
    ((GluingPattern.annulus.foot (.inl 0) : ℕ) + 1,
        (GluingPattern.annulus.foot (.inr 0) : ℕ) + 1) = (1, 2) ∧
      ((GluingPattern.puncturedTorus.foot (.inl 0) : ℕ) + 1,
        (GluingPattern.puncturedTorus.foot (.inr 0) : ℕ) + 1,
        (GluingPattern.puncturedTorus.foot (.inl 1) : ℕ) + 1,
        (GluingPattern.puncturedTorus.foot (.inr 1) : ℕ) + 1) = (1, 3, 2, 4) := by
  decide

/-- `F_A = a_{Ann}` (BZBJ §1.3.1): for the rank-1 pattern of the annulus, whose single factor
crosses nothing, the product of `a_P` is the product of `F_A` (on `𝟙 ⊗ F_A`) and its unit is the
unit `η` of `F_A`.
Catalogue: qt-con-the-algebra-a-p-associated-to-a-gluing-pattern. -/
theorem algebraMul_agreement {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (A : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint] :
    GluingPattern.annulus.algebraMul A =
        ((λ_ A.X).hom ⊗ₘ (λ_ A.X).hom) ≫ A.mul ≫ (λ_ A.X).inv ∧
      GluingPattern.annulus.algebraUnit A = A.one ≫ (λ_ A.X).inv := by
  refine ⟨?_, ?_⟩
  · simp only [GluingPattern.algebraMul, GluingPattern.tensorPowMul, GluingPattern.passAcross]
    monoidal
  · simp only [GluingPattern.algebraUnit, GluingPattern.tensorPowUnit]
    monoidal

/-- The cross relations of `a_P` (Definition 5.11): the two handles of `T² ∖ D²` are positively
linked and cross by `L`; the two handles of `Ann ⊔ Ann` are positively unlinked and cross by the
braiding `β` (the braided tensor product `F_A ⊗̃ F_A`).
Catalogue: qt-con-the-algebra-a-p-associated-to-a-gluing-pattern. -/
theorem crossing_agreement {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    {F : C} (L N : F ⊗ F ≅ F ⊗ F) :
    GluingPattern.puncturedTorus.crossing L N 0 1 = L.hom ∧
      (GluingPattern.annulus.sum GluingPattern.annulus).crossing L N 0 1 = (β_ F F).hom :=
  ⟨rfl, rfl⟩

end RibbonSanity
