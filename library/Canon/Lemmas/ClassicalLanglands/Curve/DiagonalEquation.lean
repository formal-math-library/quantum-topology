import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.GraphChart
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Points
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# The equation of the diagonal of a smooth curve

Near every point of the diagonal of the square of a smooth curve `X` over a field, the difference
`x ⊗ 1 - 1 ⊗ x` of the two inverse images of a coordinate `x` is a unit off the diagonal and
divides the difference of the inverse images of every function.  So it is a local equation of the
diagonal, and on a slice `X × a` it is a local parameter at `a`.

## Main definitions

* `AlgebraicGeometry.twoPointDiff`: the difference of the two inverse images of a function.

## Main results

* `AlgebraicGeometry.exists_diagonal_equation`: the equation.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The pairs of points both of which lie in an open subset. -/
abbrev bothPreimage (O : X.left.Opens) : (X ⊗ X).left.Opens :=
  (fst X X).left ⁻¹ᵁ O ⊓ (snd X X).left ⁻¹ᵁ O

/-- The difference of the two inverse images of a function. -/
def twoPointDiff {O : X.left.Opens} (g : Γ(X.left, O)) :
    Γ((X ⊗ X).left, bothPreimage O) :=
  (fst X X).left.appLE O _ inf_le_left g - (snd X X).left.appLE O _ inf_le_right g

/-- The difference commutes with restriction. -/
theorem twoPointDiff_map {O O' : X.left.Opens} (h : O' ≤ O) (g : Γ(X.left, O)) :
    twoPointDiff (X.left.presheaf.map (homOfLE h).op g) =
      (X ⊗ X).left.presheaf.map (homOfLE (inf_le_inf ((fst X X).left.preimage_mono h)
        ((snd X X).left.preimage_mono h))).op (twoPointDiff g) := by
  simp only [twoPointDiff, map_sub, ← CategoryTheory.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

/-- The difference is a derivation on the two inverse images. -/
theorem fst_appLE_mul_twoPointDiff {O : X.left.Opens} (a g : Γ(X.left, O)) :
    (fst X X).left.appLE O _ inf_le_left a * twoPointDiff g =
      twoPointDiff (a * g) -
        (snd X X).left.appLE O (bothPreimage O) inf_le_right g * twoPointDiff a := by
  simp only [twoPointDiff, map_mul]
  ring

/-- Every point of a smooth curve has an affine neighbourhood with a coordinate over which it is
formally unramified. -/
theorem exists_unramified_coordinate [SmoothOfRelativeDimension 1 X.hom] (p : X.left) :
    ∃ (U : X.left.Opens) (_ : IsAffineOpen U), p ∈ U ∧
      letI : Algebra k Γ(X.left, U) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        X.hom.appLE ⊤ U (fun _ _ => trivial)).hom.toAlgebra
      Algebra.FiniteType k Γ(X.left, U) ∧ ∃ x : Γ(X.left, U),
        (Polynomial.aeval x : Polynomial k →ₐ[k] Γ(X.left, U)).toRingHom.FormallyUnramified := by
  obtain ⟨U', -, V, hV, hxV, e, hsm⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := X.hom) p
  obtain rfl : U' = ⊤ := top_le_iff.1 fun x _ => by
    rw [Subsingleton.elim x (X.hom p)]
    exact e hxV
  refine ⟨V, hV, hxV, ?_⟩
  let _ : Algebra k Γ(X.left, V) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    X.hom.appLE ⊤ V e).hom.toAlgebra
  have hsm' : (algebraMap k Γ(X.left, V)).IsStandardSmoothOfRelativeDimension (1 + 0) :=
    RingHom.IsStandardSmoothOfRelativeDimension.comp hsm
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap] at hsm'
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 k Γ(X.left, V)
  let e₁ : Polynomial k ≃ₐ[k] MvPolynomial (Fin 1) k :=
    ((MvPolynomial.renameEquiv k (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.uniqueAlgEquiv k PUnit.{1})).symm
  have := hsm'.isStandardSmooth
  refine ⟨inferInstance, g (e₁ Polynomial.X), ?_⟩
  rw [show (Polynomial.aeval (g (e₁ Polynomial.X)) : Polynomial k →ₐ[k] Γ(X.left, V)) =
    g.comp e₁.toAlgHom from Polynomial.algHom_ext (by simp)]
  exact (RingHom.Etale.iff_flat_and_formallyUnramified.1
    (RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e₁.bijective) hg)).2.1

/-- A function on an affine open is pulled back along the map of spectra of a ring map to its
image. -/
theorem appLE_SpecMap_fromSpec {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U)
    {S : CommRingCat.{u}} (φ : Γ(Y, U) ⟶ S) (h : ⊤ ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U) :
    (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ h = φ ≫ (Scheme.ΓSpecIso S).inv := by
  simp only [Scheme.Hom.comp_appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
  erw [Scheme.Hom.map_appLE]
  exact (Scheme.ΓSpecIso_inv_naturality φ).symm.trans (congrArg _ (by simp))

section Chart

variable {U : X.left.Opens} (hU : IsAffineOpen U) [Algebra k Γ(X.left, U)]

/-- A map from the spectrum of `A ⊗ A` is the chart of the square of the affine open with ring
`A` when it lifts the two inclusions and sends the diagonal to the diagonal. -/
structure IsSquareChart
    (j : Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U))) ⟶ (X ⊗ X).left) : Prop where
  /-- The chart is open. -/
  isOpenImmersion : IsOpenImmersion j
  /-- The first projection is the first inclusion. -/
  fst_eq : j ≫ (fst X X).left =
    Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ hU.fromSpec
  /-- The second projection is the second inclusion. -/
  snd_eq : j ≫ (snd X X).left = Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : _ →ₐ[k] _).toRingHom) ≫ hU.fromSpec
  /-- The diagonal goes to the diagonal. -/
  diag_eq : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' k :
    Γ(X.left, U) ⊗[k] Γ(X.left, U) →ₐ[k] Γ(X.left, U)).toRingHom) ≫ j =
      hU.fromSpec ≫ (lift (𝟙 X) (𝟙 X)).left

/-- The square of an affine open has a chart. -/
theorem exists_isSquareChart
    (hbase : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = hU.fromSpec ≫ X.hom) :
    ∃ j, IsSquareChart hU j := by
  let w : (Spec (.of Γ(X.left, U))).asOver (Spec (.of k)) ⟶ X := Over.homMk hU.fromSpec hbase.symm
  let J := specTensorHom (k := k) Γ(X.left, U) Γ(X.left, U) ≫ (w ⊗ₘ w)
  have hw : IsOpenImmersion w.left := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  have : IsOpenImmersion (w ⊗ₘ w).left := by
    rw [Over.tensorHom_left]
    infer_instance
  have : IsIso (specTensorHom (k := k) Γ(X.left, U) Γ(X.left, U)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (specTensorHom (k := k) Γ(X.left, U) Γ(X.left, U))))
  have hJfst : J ≫ fst X X = algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ w := by
    simp only [J, Category.assoc, tensorHom_fst]
    rw [specTensorHom, lift_fst_assoc]
  have hJsnd : J ≫ snd X X = algHomEquivSpec Algebra.TensorProduct.includeRight ≫ w := by
    simp only [J, Category.assoc, tensorHom_snd]
    rw [specTensorHom, lift_snd_assoc]
  have hJdiag : algHomEquivSpec (Algebra.TensorProduct.lmul' k :
      Γ(X.left, U) ⊗[k] Γ(X.left, U) →ₐ[k] Γ(X.left, U)) ≫ J = w ≫ lift (𝟙 X) (𝟙 X) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hJfst, ← algHomEquivSpec_comp_assoc,
        show (Algebra.TensorProduct.lmul' k).comp Algebra.TensorProduct.includeLeft =
          AlgHom.id k Γ(X.left, U) from AlgHom.ext fun a => by simp, algHomEquivSpec_id,
        Category.id_comp, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, hJsnd, ← algHomEquivSpec_comp_assoc,
        show (Algebra.TensorProduct.lmul' k).comp Algebra.TensorProduct.includeRight =
          AlgHom.id k Γ(X.left, U) from AlgHom.ext fun a => by simp, algHomEquivSpec_id,
        Category.id_comp, Category.assoc, lift_snd, Category.comp_id]
  exact ⟨J.left, inferInstanceAs (IsOpenImmersion
      ((specTensorHom (k := k) Γ(X.left, U) Γ(X.left, U)).left ≫ (w ⊗ₘ w).left)),
    congrArg CommaMorphism.left hJfst, congrArg CommaMorphism.left hJsnd,
    congrArg CommaMorphism.left hJdiag⟩

variable {hU} {j : Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U))) ⟶ (X ⊗ X).left}
  (hj : IsSquareChart hU j)

include hj in
/-- The chart consists of pairs of points of the affine open. -/
theorem IsSquareChart.mem_bothPreimage (q) : j q ∈ bothPreimage U := by
  refine ⟨?_, ?_⟩
  · show (j ≫ (fst X X).left) q ∈ U
    rw [hj.fst_eq]
    exact hU.range_fromSpec.le ⟨_, rfl⟩
  · show (j ≫ (snd X X).left) q ∈ U
    rw [hj.snd_eq]
    exact hU.range_fromSpec.le ⟨_, rfl⟩

include hj in
/-- The chart lies in the pairs of points of the affine open. -/
theorem IsSquareChart.le_preimage :
    (⊤ : (Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))).Opens) ≤ j ⁻¹ᵁ bothPreimage U :=
  fun q _ => hj.mem_bothPreimage q

include hj in
/-- The difference of the inverse images of `a` is `a ⊗ 1 - 1 ⊗ a` on the chart. -/
theorem IsSquareChart.appLE_twoPointDiff (a : Γ(X.left, U)) :
    j.appLE (bothPreimage U) ⊤ hj.le_preimage (twoPointDiff a) =
      (Scheme.ΓSpecIso _).inv (a ⊗ₜ[k] (1 : Γ(X.left, U)) - (1 : Γ(X.left, U)) ⊗ₜ[k] a) := by
  have key : ∀ (π : (X ⊗ X).left ⟶ X.left) (φ : Γ(X.left, U) ⟶ .of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))
      (_ : j ≫ π = Spec.map φ ≫ hU.fromSpec) (e : bothPreimage U ≤ π ⁻¹ᵁ U),
      π.appLE U _ e ≫ j.appLE (bothPreimage U) ⊤ hj.le_preimage =
        φ ≫ (Scheme.ΓSpecIso _).inv := fun π φ hπ e => by
    rw [Scheme.Hom.appLE_comp_appLE]
    simp only [hπ]
    exact appLE_SpecMap_fromSpec hU φ _
  rw [twoPointDiff, map_sub, map_sub]
  exact congrArg₂ (· - ·) (ConcreteCategory.congr_hom (key _ _ hj.fst_eq _) a)
    (ConcreteCategory.congr_hom (key _ _ hj.snd_eq _) a)

include hj in
/-- At a point of the chart the differences are the images of the `a ⊗ 1 - 1 ⊗ a` under a map
that inverts what does not vanish at the point. -/
theorem IsSquareChart.exists_germ (q) :
    ∃ ψ : Γ(X.left, U) ⊗[k] Γ(X.left, U) →+* (X ⊗ X).left.presheaf.stalk (j q),
      (∀ a : Γ(X.left, U),
        (X ⊗ X).left.presheaf.germ _ (j q) (hj.mem_bothPreimage q) (twoPointDiff a) =
          ψ (a ⊗ₜ[k] (1 : Γ(X.left, U)) - (1 : Γ(X.left, U)) ⊗ₜ[k] a)) ∧
      ∀ s, s ∉ q.asIdeal → IsUnit (ψ s) := by
  have := hj.isOpenImmersion
  let φ := (Scheme.ΓSpecIso (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))).inv ≫
    (Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))).presheaf.germ ⊤ q trivial
  refine ⟨(φ ≫ inv (j.stalkMap q)).hom, fun a => ?_, fun s hs => ?_⟩
  · apply (ConcreteCategory.bijective_of_isIso (j.stalkMap q)).1
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, CategoryTheory.comp_apply]
    refine (Scheme.Hom.germ_stalkMap_apply j _ q (hj.mem_bothPreimage q) _).trans ?_
    rw [CategoryTheory.comp_apply, ← hj.appLE_twoPointDiff a]
    delta Scheme.Hom.appLE
    rw [CategoryTheory.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ q _ _).symm
  · refine (IsUnit.map (inv (j.stalkMap q)).hom ?_)
    show IsUnit ((Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))).presheaf.germ ⊤ q trivial _)
    rw [← Scheme.mem_basicOpen (Spec (.of (Γ(X.left, U) ⊗[k] Γ(X.left, U)))) (U := ⊤) _ q trivial,
      basicOpen_eq_of_affine']
    show (Scheme.ΓSpecIso _).hom ((Scheme.ΓSpecIso _).inv s) ∉ q.asIdeal
    exact fun h => hs ((Iso.inv_hom_id_apply (Scheme.ΓSpecIso _) s) ▸ h)

include hj in
/-- Off the diagonal some `a ⊗ 1 - 1 ⊗ a` does not vanish. -/
theorem IsSquareChart.exists_notMem_of_notMem_range (q)
    (hq : j q ∉ Set.range (lift (𝟙 X) (𝟙 X)).left) :
    ∃ a : Γ(X.left, U),
      a ⊗ₜ[k] (1 : Γ(X.left, U)) - (1 : Γ(X.left, U)) ⊗ₜ[k] a ∉ q.asIdeal := by
  by_contra! hall
  have hle : RingHom.ker (Algebra.TensorProduct.lmul' k :
      Γ(X.left, U) ⊗[k] Γ(X.left, U) →ₐ[k] Γ(X.left, U)) ≤ q.asIdeal := by
    refine le_of_eq_of_le (KaehlerDifferential.span_range_eq_ideal k Γ(X.left, U)).symm ?_
    rw [Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    exact (q.asIdeal.neg_mem_iff).1 (by simpa using hall a)
  obtain ⟨r, hr⟩ : q ∈ Set.range (PrimeSpectrum.comap (Algebra.TensorProduct.lmul' k :
      Γ(X.left, U) ⊗[k] Γ(X.left, U) →ₐ[k] Γ(X.left, U)).toRingHom) := by
    rw [range_comap_of_surjective _ _ fun a => ⟨a ⊗ₜ 1, by simp⟩]
    exact hle
  refine hq ⟨hU.fromSpec r, ?_⟩
  rw [← hr]
  exact congrArg (fun φ : Spec _ ⟶ (X ⊗ X).left => φ r) hj.diag_eq.symm

include hj in
/-- On the diagonal a coordinate difference that divides the differences of the functions on the
piece divides the differences of all functions. -/
theorem IsSquareChart.dvd_germ_twoPointDiff {x : Γ(X.left, U)}
    {e : Γ(X.left, U) ⊗[k] Γ(X.left, U)} (q) (hq : 1 - e ∉ q.asIdeal)
    (hmul : ∀ a : Γ(X.left, U), ∃ c,
      (1 - e) * (a ⊗ₜ[k] (1 : Γ(X.left, U)) - (1 : Γ(X.left, U)) ⊗ₜ[k] a) =
        c * (x ⊗ₜ[k] (1 : Γ(X.left, U)) - (1 : Γ(X.left, U)) ⊗ₜ[k] x))
    (hy : j q ∈ Set.range (lift (𝟙 X) (𝟙 X)).left) {O : X.left.Opens} (g : Γ(X.left, O))
    (hyO : j q ∈ bothPreimage O) :
    (X ⊗ X).left.presheaf.germ _ (j q) (hj.mem_bothPreimage q) (twoPointDiff x) ∣
      (X ⊗ X).left.presheaf.germ _ (j q) hyO (twoPointDiff g) := by
  obtain ⟨ψ, hψ, hu⟩ := hj.exists_germ q
  obtain ⟨r, hr⟩ := hy
  have hr₁ : (fst X X).left (j q) = r := by
    rw [← hr]; exact congrArg (fun φ => φ.left r) (lift_fst (𝟙 X) (𝟙 X))
  have hr₂ : (snd X X).left (j q) = r := by
    rw [← hr]; exact congrArg (fun φ => φ.left r) (lift_snd (𝟙 X) (𝟙 X))
  obtain ⟨a, haO, hra⟩ := hU.exists_basicOpen_le ⟨r, show r ∈ O from hr₁ ▸ hyO.1⟩
    (show r ∈ U from hr₁ ▸ (hj.mem_bothPreimage q).1)
  have hDU : X.left.basicOpen a ≤ U := X.left.basicOpen_le a
  have := hU.isLocalization_basicOpen a
  obtain ⟨⟨a₀, _, n, rfl⟩, hsurj⟩ :=
    IsLocalization.surj (Submonoid.powers a) (X.left.presheaf.map (homOfLE haO).op g)
  change X.left.presheaf.map (homOfLE haO).op g * X.left.presheaf.map (homOfLE hDU).op (a ^ n) =
    X.left.presheaf.map (homOfLE hDU).op a₀ at hsurj
  have hyD : j q ∈ bothPreimage (X.left.basicOpen a) :=
    ⟨show _ ∈ X.left.basicOpen a from hr₁ ▸ hra, show _ ∈ X.left.basicOpen a from hr₂ ▸ hra⟩
  let G := ((X ⊗ X).left.presheaf.germ _ (j q) hyD).hom
  have hres : ∀ {O' : X.left.Opens} (h : X.left.basicOpen a ≤ O') (b : Γ(X.left, O'))
      (hb : j q ∈ bothPreimage O'),
      G (twoPointDiff (X.left.presheaf.map (homOfLE h).op b)) =
        (X ⊗ X).left.presheaf.germ _ (j q) hb (twoPointDiff b) := fun h b hb => by
    rw [twoPointDiff_map h]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hdiv : ∀ b : Γ(X.left, U),
      (X ⊗ X).left.presheaf.germ _ (j q) (hj.mem_bothPreimage q) (twoPointDiff x) ∣
        G (twoPointDiff (X.left.presheaf.map (homOfLE hDU).op b)) := fun b => by
    obtain ⟨c, hc⟩ := hmul b
    rw [hres hDU b (hj.mem_bothPreimage q), hψ, hψ]
    refine (IsUnit.dvd_mul_left (hu _ hq)).1 ⟨ψ c, ?_⟩
    rw [← map_mul, hc, map_mul, mul_comm]
  have hleib := congrArg G (fst_appLE_mul_twoPointDiff
    (X.left.presheaf.map (homOfLE hDU).op (a ^ n)) (X.left.presheaf.map (homOfLE haO).op g))
  rw [mul_comm (X.left.presheaf.map (homOfLE hDU).op (a ^ n)), hsurj, map_mul G, map_sub G,
    map_mul G] at hleib
  have hunit : IsUnit (G ((fst X X).left.appLE _ _ inf_le_left
      (X.left.presheaf.map (homOfLE hDU).op (a ^ n)))) := by
    refine IsUnit.map G (IsUnit.map _ ?_)
    rw [map_pow]
    exact IsUnit.pow n (RingedSpace.isUnit_res_basicOpen _ a)
  rw [← hres haO g hyO]
  refine (IsUnit.dvd_mul_left hunit).1 ?_
  rw [hleib]
  exact dvd_sub (hdiv a₀) (dvd_mul_of_dvd_right (hdiv (a ^ n)) _)

end Chart

/-- Some `e` vanishing on the diagonal has `(1 - e) (a ⊗ 1 - 1 ⊗ a)` divisible by
`x ⊗ 1 - 1 ⊗ x` for every `a`, when the algebra is unramified over the coordinate `x`. -/
theorem exists_sub_mul_eq {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {x : A}
    (hunr : (Polynomial.aeval x : Polynomial k →ₐ[k] A).toRingHom.FormallyUnramified) :
    ∃ e : A ⊗[k] A, Algebra.TensorProduct.lmul' k e = 0 ∧ ∀ a : A, ∃ c,
      (1 - e) * (a ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] a) =
        c * (x ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] x) := by
  let σ : A ⊗[k] A →ₐ[A] A :=
    Algebra.TensorProduct.lift (AlgHom.id A A) (AlgHom.id k A) fun _ _ => .all _ _
  have hσ : ∀ z, σ z = Algebra.TensorProduct.lmul' k z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [σ]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  obtain ⟨e, he, hmul⟩ := BeilinsonDrinfeldGrassmannian.exists_mem_ker_mul_mem_span
    ((1 : A) ⊗ₜ[k] x)
    (BeilinsonDrinfeldGrassmannian.formallyUnramified_aeval_one_tmul A hunr) σ
  refine ⟨e, (hσ e).symm.trans he, fun a => ?_⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
    (hmul (a ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] a) (by simp [RingHom.mem_ker, σ]))
  refine ⟨-c, ?_⟩
  rw [← hc, show σ ((1 : A) ⊗ₜ[k] x) = x by simp [σ], Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

/-- The equation of the diagonal over an affine open with an unramified coordinate. -/
theorem exists_diagonal_equation_of_isAffineOpen {U : X.left.Opens} (hU : IsAffineOpen U)
    [Algebra k Γ(X.left, U)] [Algebra.FiniteType k Γ(X.left, U)]
    (hbase : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = hU.fromSpec ≫ X.hom)
    (x : Γ(X.left, U))
    (hunr : (Polynomial.aeval x : Polynomial k →ₐ[k] Γ(X.left, U)).toRingHom.FormallyUnramified) :
    ∃ (W : (X ⊗ X).left.Opens) (hW : W ≤ bothPreimage U),
      (∀ q ∈ U, (lift (𝟙 X) (𝟙 X)).left q ∈ W) ∧
      (∀ y (hy : y ∈ W), y ∉ Set.range (lift (𝟙 X) (𝟙 X)).left →
        IsUnit ((X ⊗ X).left.presheaf.germ _ y (hW hy) (twoPointDiff x))) ∧
      ∀ y (hy : y ∈ W) {O : X.left.Opens} (g : Γ(X.left, O)) (hyO : y ∈ bothPreimage O),
        (X ⊗ X).left.presheaf.germ _ y (hW hy) (twoPointDiff x) ∣
          (X ⊗ X).left.presheaf.germ _ y hyO (twoPointDiff g) := by
  obtain ⟨j, hj⟩ := exists_isSquareChart hU hbase
  obtain ⟨e, he, hmul⟩ := exists_sub_mul_eq hunr
  have := hj.isOpenImmersion
  -- the coordinate difference is a unit off the diagonal
  have hoff : ∀ q, (1 - e : Γ(X.left, U) ⊗[k] Γ(X.left, U)) ∉ q.asIdeal →
      j q ∉ Set.range (lift (𝟙 X) (𝟙 X)).left →
      IsUnit ((X ⊗ X).left.presheaf.germ _ (j q) (hj.mem_bothPreimage q) (twoPointDiff x)) := by
    intro q hq hy
    obtain ⟨ψ, hψ, hu⟩ := hj.exists_germ q
    obtain ⟨a, ha⟩ := hj.exists_notMem_of_notMem_range q hy
    obtain ⟨c, hc⟩ := hmul a
    rw [hψ x]
    exact hu _ fun ht =>
      (q.isPrime.mem_or_mem (hc ▸ q.asIdeal.mul_mem_left c ht)).elim hq ha
  let W : (X ⊗ X).left.Opens := j ''ᵁ PrimeSpectrum.basicOpen (1 - e)
  have hW : W ≤ bothPreimage U := by
    rintro _ ⟨q, -, rfl⟩
    exact hj.mem_bothPreimage q
  refine ⟨W, hW, fun q hq => ?_, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := hU.range_fromSpec.ge hq
    refine ⟨PrimeSpectrum.comap (Algebra.TensorProduct.lmul' k :
      Γ(X.left, U) ⊗[k] Γ(X.left, U) →ₐ[k] Γ(X.left, U)).toRingHom r, ?_,
      congrArg (fun φ : Spec _ ⟶ (X ⊗ X).left => φ r) hj.diag_eq⟩
    show _ ∈ PrimeSpectrum.basicOpen (1 - e)
    rw [PrimeSpectrum.mem_basicOpen]
    intro h
    refine r.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h1 : Algebra.TensorProduct.lmul' k (1 - e) = (1 : Γ(X.left, U)) := by
      rw [map_sub, map_one, he, sub_zero]
    exact h1 ▸ h
  · rintro _ ⟨q, hq, rfl⟩ hy
    exact hoff q hq hy
  · rintro y ⟨q, hq, rfl⟩ O g hyO
    by_cases hy : j q ∈ Set.range (lift (𝟙 X) (𝟙 X)).left
    · exact hj.dvd_germ_twoPointDiff q hq hmul hy g hyO
    · exact (hoff q hq hy).dvd

/-- **The equation of the diagonal** near one of its points: a function `x` on `U ∋ p` such that
on a neighbourhood `W` of the diagonal of `U` the difference of its inverse images is a unit off
the diagonal and divides the difference of the inverse images of every function. -/
theorem exists_diagonal_equation [SmoothOfRelativeDimension 1 X.hom] (p : X.left) :
    ∃ (U : X.left.Opens) (_ : p ∈ U) (x : Γ(X.left, U)) (W : (X ⊗ X).left.Opens)
      (hW : W ≤ bothPreimage U),
      (∀ q ∈ U, (lift (𝟙 X) (𝟙 X)).left q ∈ W) ∧
      (∀ y (hy : y ∈ W), y ∉ Set.range (lift (𝟙 X) (𝟙 X)).left →
        IsUnit ((X ⊗ X).left.presheaf.germ _ y (hW hy) (twoPointDiff x))) ∧
      ∀ y (hy : y ∈ W) {O : X.left.Opens} (g : Γ(X.left, O)) (hyO : y ∈ bothPreimage O),
        (X ⊗ X).left.presheaf.germ _ y (hW hy) (twoPointDiff x) ∣
          (X ⊗ X).left.presheaf.germ _ y hyO (twoPointDiff g) := by
  obtain ⟨U, hU, hpU, hft, x, hunr⟩ := exists_unramified_coordinate p
  let alg : Algebra k Γ(X.left, U) := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    X.hom.appLE ⊤ U (fun _ _ => trivial)).hom.toAlgebra
  have hbase : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X.left, U))) = hU.fromSpec ≫ X.hom := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU
      (fun _ _ => trivial), IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  exact ⟨U, hpU, x, @exists_diagonal_equation_of_isAffineOpen k _ X U hU alg hft hbase x hunr⟩

end AlgebraicGeometry
