import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.DetCoordinates
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteFibre
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Iso
import Mathlib.LinearAlgebra.DFinsupp

/-!
# A scheme with a family of bundles of large degree with finite fibres is projective

Let a proper scheme over an algebraically closed field carry, on the opens of a cover, bundles
without first cohomology on a two-chart curve, of degree large against the genus, that agree
locally on the overlaps. If each class occurs at finitely many points, the scheme is projective:
the determinants of the evaluations at `2n` points are coordinates separating points up to finite
sets.

## Main results

* `AlgebraicGeometry.exists_isClosedImmersion_of_bundleFamily`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u v

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {L L' : C.Bundle R}

/-- Isomorphic bundles have isomorphic sections, fibres and split evaluations. -/
theorem exists_splitSections_congr [DecidableEq (C.A →ₐ[k] k)] (φ : Iso L L')
    (P : Finset (C.A →ₐ[k] k)) :
    ∃ (p : (LinearMap.ker L.cech × LinearMap.ker L.cech) ≃ₗ[R]
        LinearMap.ker L'.cech × LinearMap.ker L'.cech)
      (q : (∀ c : P, L.fibreAt c.1) ≃ₗ[R] ∀ c : P, L'.fibreAt c.1),
      ∀ s z, L'.splitSections P s (p z) = q (L.splitSections P s z) := by
  let f : (L.M₀ × L.M₁) ≃ₗ[R] L'.M₀ × L'.M₁ :=
    (φ.equiv₀.restrictScalars R).prodCongr (φ.equiv₁.restrictScalars R)
  have hker : (LinearMap.ker L.cech).map f.toLinearMap = LinearMap.ker L'.cech := by
    ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
      LinearMap.mem_ker, show f y = (φ.equiv₀ y.1, φ.equiv₁ y.2) from rfl, φ.cech_equiv,
      LinearEquiv.map_eq_zero_iff]
  have hvan : ∀ e : C.A →ₐ[k] k,
      (L.vanishingAt e).map ((φ.equiv.restrictScalars R).toLinearMap) = L'.vanishingAt e :=
    fun e ↦ by
    rw [vanishingAt, vanishingAt, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨⟨a, m⟩, rfl⟩, rfl⟩
      exact ⟨(a, φ.equiv m), by simp [← algebraMap_smul (R ⊗[k] C.A) (algebraMap k R (e a))]⟩
    · rintro ⟨⟨a, m⟩, rfl⟩
      obtain ⟨m, rfl⟩ := φ.equiv.surjective m
      exact ⟨_, ⟨(a, m), rfl⟩,
        by simp [← algebraMap_smul (R ⊗[k] C.A) (algebraMap k R (e a))]⟩
  let p := (f.submoduleMap (LinearMap.ker L.cech)).trans (LinearEquiv.ofEq _ _ hker)
  let q : ∀ e : C.A →ₐ[k] k, L.fibreAt e ≃ₗ[R] L'.fibreAt e := fun e ↦
    Submodule.Quotient.equiv _ _ (φ.equiv.restrictScalars R) (hvan e)
  refine ⟨p.prodCongr p, LinearEquiv.piCongrRight fun c : P ↦ q c.1, fun s z ↦ ?_⟩
  refine splitEval_comm (fun c : P ↦ L.evalSection c.1) p (fun c : P ↦ q c.1) (fun c a ↦ ?_) s z
  simp only [evalSection_apply, q, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  exact congrArg Submodule.Quotient.mk (φ.equiv_ι₀ a.1.1).symm

end ClassicalLanglands.Picard.TwoChartCurve.Bundle

namespace AlgebraicGeometry

open ClassicalLanglands.Picard

variable {k : Type u} [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))

/-- The functions on an open as an algebra over the base. -/
noncomputable abbrev baseAlgebra (V : Y.Opens) : Algebra k Γ(Y, V) :=
  (baseHom s V).toAlgebra

/-- Restriction is a map over the base. -/
theorem isScalarTower_baseAlgebra {U V : Y.Opens} (h : V ≤ U) :
    letI := baseAlgebra s U
    letI := baseAlgebra s V
    letI := restrictAlgebra h
    IsScalarTower k Γ(Y, U) Γ(Y, V) := by
  let := baseAlgebra s U
  let := baseAlgebra s V
  let := restrictAlgebra h
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra]
  exact (map_baseHom s h x).symm

/-- The values at a rational point are a map over the base. -/
theorem isScalarTower_baseAlgebra_point {a : Spec (.of k) ⟶ Y} (ha : a ≫ s = 𝟙 _) {V : Y.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ V) :
    letI := baseAlgebra s V
    letI := pointAlgebra a h
    IsScalarTower k Γ(Y, V) k := by
  let := baseAlgebra s V
  let := pointAlgebra a h
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, baseHom]
  simp only [← ConcreteCategory.comp_apply, Category.assoc,
    Scheme.Hom.appLE_comp_appLE_assoc, ha]
  have h1 : (𝟙 (Spec (.of k)) : _ ⟶ _).appLE ⊤ ⊤ le_top = 𝟙 _ :=
    (Scheme.Hom.app_eq_appLE (𝟙 (Spec (.of k))) (U := ⊤)).symm.trans (Scheme.Hom.id_app ⊤)
  rw [h1, Category.id_comp, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rfl

section Family

variable (C : TwoChartCurve k) {ι : Type v} {U : ι → Y.Opens}
  (L : ∀ i, letI := baseAlgebra s (U i); C.Bundle Γ(Y, U i))
  (hd : ∀ i, letI := baseAlgebra s (U i); Function.Surjective (L i).cech)
  (hcompat : ∀ (i j : ι) (y : Y), y ∈ U i → y ∈ U j → ∃ V : Y.Opens, y ∈ V ∧
    ∀ (W : Y.Opens) (hi : W ≤ U i) (hj : W ≤ U j), W ≤ V →
      letI := baseAlgebra s (U i)
      letI := baseAlgebra s (U j)
      letI := baseAlgebra s W
      letI := restrictAlgebra hi
      letI := restrictAlgebra hj
      haveI := isScalarTower_baseAlgebra s hi
      haveI := isScalarTower_baseAlgebra s hj
      Nonempty (TwoChartCurve.Bundle.Iso ((L i).baseChange Γ(Y, W)) ((L j).baseChange Γ(Y, W))))
  (P : Finset (C.A →ₐ[k] k)) {m : ℕ} (ε : Fin m ≃ P)

attribute [local instance] Classical.propDecidable

/-- The pairs of sections of the bundle on an open. -/
noncomputable abbrev pairSections (i : ι) : Type u :=
  letI := baseAlgebra s (U i)
  LinearMap.ker (L i).cech × LinearMap.ker (L i).cech

/-- The values at the points. -/
noncomputable abbrev pointValues (i : ι) : Type u :=
  letI := baseAlgebra s (U i)
  ∀ x : P, (L i).fibreAt x.1

set_option maxHeartbeats 800000 in
/-- The split evaluations of a family of bundles at a set of points. -/
noncomputable def bundleDetFamily : DetFamily Y U (Finset (Fin m)) where
  P := pairSections s C L
  Q := pointValues s C L P
  addCommGroupP i := letI := baseAlgebra s (U i); inferInstance
  addCommGroupQ i := letI := baseAlgebra s (U i); inferInstance
  moduleP i := letI := baseAlgebra s (U i); inferInstance
  moduleQ i := letI := baseAlgebra s (U i); inferInstance
  finiteP i := by
    let := baseAlgebra s (U i)
    have := ((L i).finite_projective_sections (hd i)).1
    infer_instance
  finiteQ i := by
    let := baseAlgebra s (U i)
    infer_instance
  projectiveP i := by
    let := baseAlgebra s (U i)
    have := ((L i).finite_projective_sections (hd i)).2
    infer_instance
  projectiveQ i :=
    letI := baseAlgebra s (U i)
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype
      (R := Γ(Y, U i)) (M := fun x : P ↦ (L i).fibreAt x.1))
  map i t :=
    letI := baseAlgebra s (U i)
    (L i).splitSections P (t.map ε.toEmbedding)
  compatible i j y hyi hyj := by
    obtain ⟨V₀, hyV₀, hV₀⟩ := hcompat i j y hyi hyj
    refine ⟨V₀, hyV₀, fun V hi hj hV ↦ ?_⟩
    let := baseAlgebra s (U i)
    let := baseAlgebra s (U j)
    let := baseAlgebra s V
    let := restrictAlgebra hi
    let := restrictAlgebra hj
    have := isScalarTower_baseAlgebra s hi
    have := isScalarTower_baseAlgebra s hj
    obtain ⟨φ⟩ := hV₀ V hi hj hV
    obtain ⟨pi, qi, hpi⟩ := (L i).exists_splitSections_baseChange Γ(Y, V) P (hd i)
    obtain ⟨pj, qj, hpj⟩ := (L j).exists_splitSections_baseChange Γ(Y, V) P (hd j)
    obtain ⟨p, q, hpq⟩ := TwoChartCurve.Bundle.exists_splitSections_congr φ P
    refine ⟨(pi.trans p).trans pj.symm, (qi.trans q).trans qj.symm, fun t z ↦ qj.injective ?_⟩
    refine (hpj _ _).symm.trans ?_
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rw [hpq, hpi]

/-- At a rational point the family is bijective as the split evaluation of the fibre is. -/
theorem isBijectiveAt_bundleDetFamily {a : Spec (.of k) ⟶ Y} (ha : a ≫ s = 𝟙 _) (i : ι)
    (h : ⊤ ≤ a ⁻¹ᵁ U i) (t : Finset (Fin m)) :
    letI := baseAlgebra s (U i)
    letI := pointAlgebra a h
    haveI := isScalarTower_baseAlgebra_point s ha h
    (bundleDetFamily s C L hd hcompat P ε).IsBijectiveAt t a ↔
      Function.Bijective (((L i).baseChange k).splitSections P (t.map ε.toEmbedding)) := by
  let := baseAlgebra s (U i)
  let := pointAlgebra a h
  have := isScalarTower_baseAlgebra_point s ha h
  refine ((bundleDetFamily s C L hd hcompat P ε).isBijectiveAt_iff_of_mem ha i h).trans ?_
  obtain ⟨p, q, hpq⟩ := (L i).exists_splitSections_baseChange k P (hd i)
  rw [← p.bijective.of_comp_iff (((L i).baseChange k).splitSections P (t.map ε.toEmbedding)),
    show ⇑(((L i).baseChange k).splitSections P (t.map ε.toEmbedding)) ∘ ⇑p = _ from funext (hpq _)]
  exact (Function.Bijective.of_comp_iff' q.bijective _).symm

include hd hcompat in
/-- A proper scheme with a family of bundles of large degree on the curve in which every class
occurs finitely often is projective. -/
theorem exists_isClosedImmersion_of_bundleFamily [IsAlgClosed k] [IsProper s] {n : ℕ}
    (hbig : 2 * (TwoChartCurve.Bundle.trivial C k).h1 + 1 ≤ n) (hU : ⨆ i, U i = ⊤)
    (heuler : ∀ (a : Spec (.of k) ⟶ Y) (ha : a ≫ s = 𝟙 _) (i : ι) (h : ⊤ ≤ a ⁻¹ᵁ U i),
      letI := baseAlgebra s (U i)
      letI := pointAlgebra a h
      haveI := isScalarTower_baseAlgebra_point s ha h
      ((L i).baseChange k).euler = n)
    (hclass : ∀ G : C.Bundle k, {a : Spec (.of k) ⟶ Y | ∃ (ha : a ≫ s = 𝟙 _) (i : ι)
      (h : ⊤ ≤ a ⁻¹ᵁ U i),
      letI := baseAlgebra s (U i)
      letI := pointAlgebra a h
      haveI := isScalarTower_baseAlgebra_point s ha h
      Nonempty (TwoChartCurve.Bundle.Iso ((L i).baseChange k) G)}.Finite) :
    ∃ (M : ℕ) (f : Y ⟶ projectiveSpaceRing M k),
      IsClosedImmersion f ∧ f ≫ projectiveSpaceToBase M k = s := by
  let ε : ∀ c : {P : Finset (C.A →ₐ[k] k) // P.card = 2 * n}, Fin (2 * n) ≃ c.1 := fun c ↦
    (finCongr c.2.symm).trans c.1.equivFin.symm
  let Φ := fun c : {P : Finset (C.A →ₐ[k] k) // P.card = 2 * n} ↦
    bundleDetFamily s C L hd hcompat c.1 (ε c)
  have hsurj : ∀ c (t : Finset c.1), ∃ t' : Finset (Fin (2 * n)), t'.map (ε c).toEmbedding = t :=
    fun c t ↦ ⟨t.map (ε c).symm.toEmbedding, by simp [Finset.map_map]⟩
  have hmem : ∀ a : Spec (.of k) ⟶ Y, ∃ i, ⊤ ≤ a ⁻¹ᵁ U i := fun a ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top (a (IsLocalRing.closedPoint k))))
    exact ⟨i, fun y _ ↦ by rwa [Subsingleton.elim y (IsLocalRing.closedPoint k)]⟩
  refine exists_isClosedImmersion_of_detFamily s Φ (fun a ha c ↦ ?_) fun a ha ↦ ?_
  · obtain ⟨i, h⟩ := hmem a
    let := baseAlgebra s (U i)
    let := pointAlgebra a h
    have := isScalarTower_baseAlgebra_point s ha h
    obtain ⟨t', -, ht'⟩ := TwoChartCurve.Bundle.exists_bijective_splitSections _
      (heuler a ha i h) hbig c.1 c.2
    obtain ⟨t, rfl⟩ := hsurj c t'
    exact ⟨t, (isBijectiveAt_bundleDetFamily s C L hd hcompat c.1 (ε c) ha i h t).2 ht'⟩
  · obtain ⟨i, h⟩ := hmem a
    let := baseAlgebra s (U i)
    let := pointAlgebra a h
    have := isScalarTower_baseAlgebra_point s ha h
    obtain ⟨S, hS, hSL⟩ := TwoChartCurve.Bundle.exists_finite_classes_of_splitSections
      (heuler a ha i h) (by omega)
    refine (hS.biUnion fun G _ ↦ hclass G).subset ?_
    rintro b ⟨hb, hpat⟩
    obtain ⟨j, hj⟩ := hmem b
    let := baseAlgebra s (U j)
    let := pointAlgebra b hj
    have := isScalarTower_baseAlgebra_point s hb hj
    obtain ⟨G, hG, hiso⟩ := hSL _ (heuler b hb j hj) fun Q t' hQ ht' ↦ by
      obtain ⟨t, rfl⟩ := hsurj ⟨Q, hQ⟩ t'
      exact (isBijectiveAt_bundleDetFamily s C L hd hcompat Q _ hb j hj t).1
        (hpat ⟨Q, hQ⟩ t ((isBijectiveAt_bundleDetFamily s C L hd hcompat Q _ ha i h t).2 ht'))
    exact Set.mem_biUnion hG ⟨hb, j, hj, hiso⟩

end Family

end AlgebraicGeometry
