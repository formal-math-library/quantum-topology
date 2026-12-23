/-
The glued values of cut sheets are bilinear in the fields on the cut.
-/
import Canon.DefectTQFT.FRS.Relabelling
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Linearity
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# Glued values

For a circle or an interval in a world sheet and fields on the cut, a glued value is the correlator
of a cut sheet with these fields carried to the double of the sheet by a gluing cobordism of the
caps.  Where such values exist and are unique they form bilinear maps: other fields may be put on
one cut sheet, and its correlators are multilinear in the fields.

## Main definitions

* `DefectTQFT.FRS.IsCircleValue`, `DefectTQFT.FRS.IsIntervalValue`: glued values.

## Main results

* `DefectTQFT.FRS.exists_circleValueMap`, `DefectTQFT.FRS.exists_intervalValueMap`: bilinearity.
-/

open CategoryTheory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section Transport

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Fields of equal types are the same morphisms, linearly. -/
theorem exists_boundaryFieldsMap {A : C} [MonObj A] {M N M₁ N₁ : Mod C A} {U U₁ : C} (hU : U₁ = U)
    (hM : M₁ = M) (hN : N₁ = N) : ∃ T : boundaryFields k M N U →ₗ[k] boundaryFields k M₁ N₁ U₁,
      ∀ ψ, Arrow.mk (T ψ).1 = Arrow.mk ψ.1 := by
  subst hU hM hN
  exact ⟨LinearMap.id, fun _ => rfl⟩

/-- Bulk fields of equal types are the same morphisms, linearly. -/
theorem exists_bulkFieldsMap [BraidedCategory C] {A : C} [MonObj A] {U V U₁ V₁ : C} (hU : U₁ = U)
    (hV : V₁ = V) : ∃ T : bulkFields k A U V →ₗ[k] bulkFields k A U₁ V₁,
      ∀ φ, Arrow.mk (T φ).1 = Arrow.mk φ.1 := by
  subst hU hV
  exact ⟨LinearMap.id, fun _ => rfl⟩

/-- A multilinear map is bilinear in two of its arguments. -/
theorem exists_bilinear_update {ι : Type*} [DecidableEq ι] {k : Type*} [Field k] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] {V A B : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (L : MultilinearMap k E V)
    (F : ∀ i, E i) {a b : ι} (hab : a ≠ b) (T : A →ₗ[k] E a) (T' : B →ₗ[k] E b) :
    ∃ G : A →ₗ[k] B →ₗ[k] V,
      ∀ x y, G x y = L (Function.update (Function.update F a (T x)) b (T' y)) := by
  refine ⟨LinearMap.mk₂ k
    (fun x y => L (Function.update (Function.update F a (T x)) b (T' y))) ?_ ?_ ?_ ?_,
    fun _ _ => rfl⟩
  · intro x x' y
    simp only [map_add, Function.update_comm hab, L.map_update_add]
  · intro c x y
    simp only [map_smul, Function.update_comm hab, L.map_update_smul]
  · intro x y y'
    simp only [map_add, L.map_update_add]
  · intro c x y
    simp only [map_smul, L.map_update_smul]

end Transport

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- The vector `w` is a glued value of the fields `φ`, `φ'` on a circle cut. -/
def IsCircleValue (Z : RTTheory k θ d) (Xd : Double X) (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ)
    {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (φ : bulkFields k A i j)
    (φ' : bulkFields k A i' j') (w : Z.obj Xd.surface) : Prop :=
  ∃ (Y : CircleCut X f r i j i' j' φ φ') (Yd : Double Y.sheet) (Pc : ArcPairs Yd.surface)
    (glue : _) (N : DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
    Y.IsFoldedData θ e e' Xd Yd Pc glue ∧ IsFoldedCobordism Pc glue N ∧
      IsCorrelator Z Yd y ∧ Z.map N y = w

/-- The vector `w` is a glued value of the fields `ψ`, `ψ'` on an interval cut. -/
def IsIntervalValue (Z : RTTheory k θ d) (Xd : Double X) (f : ℝ × ℝ → X.carrier) (r : ℝ)
    {M N : Mod C A} {U U' : C} (e : U ≅ U'ᘁ) (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') (w : Z.obj Xd.surface) : Prop :=
  ∃ (Y : IntervalCut X f r M N U U' ψ ψ') (Yd : Double Y.sheet) (Pc : ArcPairs Yd.surface)
    (glue : _) (W : DecoratedCobordism Yd.surface Xd.surface) (y : Z.obj Yd.surface),
    Y.IsFoldedData θ e Xd Yd Pc glue ∧ IsFoldedCobordism Pc glue W ∧
      IsCorrelator Z Yd y ∧ Z.map W y = w

variable (Z : RTTheory k θ d) (hW : ∀ (W : WorldSheet k A) (Wd : Double W),
  ∃! x, IsCorrelator Z Wd x)

include hW

/-- **Glued values on a circle are bilinear.** -/
theorem exists_circleValueMap (Xd : Double X) {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ}
    {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ)
    (hex : ∃ w, IsCircleValue Z Xd f r e e' (0 : bulkFields k A i j) (0 : bulkFields k A i' j') w)
    (huniq : ∀ φ φ' w w', IsCircleValue Z Xd f r e e' φ φ' w →
      IsCircleValue Z Xd f r e e' φ φ' w' → w = w') :
    ∃ G : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] Z.obj Xd.surface,
      ∀ φ φ' w, w = G φ φ' ↔ IsCircleValue Z Xd f r e e' φ φ' w := by
  classical
  obtain ⟨-, Y, Yd, Pc, glue, N, -, hH, hN, -, -⟩ := hex
  obtain ⟨L, hL⟩ := exists_correlatorMap Z Yd fun F F' => hW _ (Yd.withFields F F')
  obtain ⟨hu1, hu2, -⟩ := Y.upper_field
  obtain ⟨hl1, hl2, -⟩ := Y.lower_field
  obtain ⟨T, hT⟩ := exists_bulkFieldsMap (k := k) (A := A) hu1 hu2
  obtain ⟨T', hT'⟩ := exists_bulkFieldsMap (k := k) (A := A) hl1 hl2
  let F₀ : ∀ c, bulkFields k A (Y.sheet.bulkLeft c) (Y.sheet.bulkRight c) := fun c =>
    ⟨Y.sheet.bulkField c, Y.sheet.bulkField_mem c⟩
  let F₀' : ∀ c, boundaryFields k (Y.sheet.bdrySource c) (Y.sheet.bdryTarget c)
      (Y.sheet.bdryColour c) := fun c => ⟨Y.sheet.bdryField c, Y.sheet.bdryField_mem c⟩
  have hab : Y.bulkEquiv (Sum.inr true) ≠ Y.bulkEquiv (Sum.inr false) := by simp
  obtain ⟨G, hG⟩ := exists_bilinear_update L F₀ hab T T'
  let E : MultilinearMap k (fun c => boundaryFields k (Y.sheet.bdrySource c) (Y.sheet.bdryTarget c)
      (Y.sheet.bdryColour c)) (Z.obj Yd.surface) →ₗ[k] Z.obj Yd.surface :=
    { toFun := fun M => M F₀', map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ⟨(G.compr₂ ((Z.map N).hom.comp E)), fun φ φ' w => ?_⟩
  have hval : IsCircleValue Z Xd f r e e' φ φ' (Z.map N (G φ φ' F₀')) := by
    let F := Function.update (Function.update F₀ (Y.bulkEquiv (Sum.inr true)) (T φ))
      (Y.bulkEquiv (Sum.inr false)) (T' φ')
    have hFold : ∀ b, Arrow.mk (F (Y.bulkEquiv (Sum.inl b))).1 = Arrow.mk (X.bulkField b) :=
      fun b => by
        rw [show F (Y.bulkEquiv (Sum.inl b)) = F₀ (Y.bulkEquiv (Sum.inl b)) by
          simp [F, Function.update_of_ne]]
        exact (Y.bulk_old b).2.2.2.2
    let Y₁ : CircleCut X f r i j i' j' φ φ' :=
      { collar := Y.collar
        sheet := Y.sheet.withFields F F₀'
        rest := Y.rest
        cap := Y.cap
        rest_smooth := Y.rest_smooth
        rest_injOn := Y.rest_injOn
        cap_smooth := Y.cap_smooth
        cap_positive := Y.cap_positive
        cap_injective := Y.cap_injective
        overlap := Y.overlap
        cover := Y.cover
        bulkEquiv := Y.bulkEquiv
        bdryEquiv := Y.bdryEquiv
        bulk_old := fun b => ⟨(Y.bulk_old b).1, (Y.bulk_old b).2.1, (Y.bulk_old b).2.2.1,
          (Y.bulk_old b).2.2.2.1, hFold b⟩
        bulk_new := Y.bulk_new
        upper_field := ⟨hu1, hu2, by
          show Arrow.mk (F (Y.bulkEquiv (Sum.inr true))).1 = _
          rw [show F (Y.bulkEquiv (Sum.inr true)) = T φ by
            simp [F]]
          exact hT φ⟩
        lower_field := ⟨hl1, hl2, by
          show Arrow.mk (F (Y.bulkEquiv (Sum.inr false))).1 = _
          rw [show F (Y.bulkEquiv (Sum.inr false)) = T' φ' by simp [F]]
          exact hT' φ'⟩
        bdry_old := Y.bdry_old
        segment_old := Y.segment_old }
    refine ⟨Y₁, Yd.withFields F F₀', ⟨Pc.num, Pc.cap, Pc.colour, Pc.coupon, Pc.contMDiffOn_cap,
      Pc.cap_injective, Pc.cap_positive, Pc.mark, Pc.mark_unique⟩, glue, N, G φ φ' F₀', hH, hN,
      (hL F F₀' _).2 ?_, rfl⟩
    rw [hG]
  refine ⟨fun h => ?_, fun h => huniq φ φ' _ _ h hval⟩
  subst h
  exact hval

/-- **Glued values on an interval are bilinear.** -/
theorem exists_intervalValueMap (Xd : Double X) {f : ℝ × ℝ → X.carrier} {r : ℝ} {M N : Mod C A}
    {U U' : C} (e : U ≅ U'ᘁ)
    (hex : ∃ w, IsIntervalValue Z Xd f r e (0 : boundaryFields k M N U)
      (0 : boundaryFields k N M U') w)
    (huniq : ∀ ψ ψ' w w', IsIntervalValue Z Xd f r e (M := M) (N := N) ψ ψ' w →
      IsIntervalValue Z Xd f r e ψ ψ' w' → w = w') :
    ∃ G : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] Z.obj Xd.surface,
      ∀ ψ ψ' w, w = G ψ ψ' ↔ IsIntervalValue Z Xd f r e ψ ψ' w := by
  classical
  obtain ⟨-, Y, Yd, Pc, glue, W, -, hH, hN, -, -⟩ := hex
  obtain ⟨L, hL⟩ := exists_correlatorMap Z Yd fun F F' => hW _ (Yd.withFields F F')
  obtain ⟨hu1, hu2, hu3, -⟩ := Y.upper_field
  obtain ⟨hl1, hl2, hl3, -⟩ := Y.lower_field
  obtain ⟨T, hT⟩ := exists_boundaryFieldsMap (k := k) hu1 hu2 hu3
  obtain ⟨T', hT'⟩ := exists_boundaryFieldsMap (k := k) hl1 hl2 hl3
  let F₀ : ∀ c, bulkFields k A (Y.sheet.bulkLeft c) (Y.sheet.bulkRight c) := fun c =>
    ⟨Y.sheet.bulkField c, Y.sheet.bulkField_mem c⟩
  let F₀' : ∀ c, boundaryFields k (Y.sheet.bdrySource c) (Y.sheet.bdryTarget c)
      (Y.sheet.bdryColour c) := fun c => ⟨Y.sheet.bdryField c, Y.sheet.bdryField_mem c⟩
  have hab : Y.bdryEquiv (Sum.inr true) ≠ Y.bdryEquiv (Sum.inr false) := by simp
  obtain ⟨G, hG⟩ := exists_bilinear_update (L F₀) F₀' hab T T'
  refine ⟨G.compr₂ (Z.map W).hom, fun ψ ψ' w => ?_⟩
  have hval : IsIntervalValue Z Xd f r e ψ ψ' (Z.map W (G ψ ψ')) := by
    let F' := Function.update (Function.update F₀' (Y.bdryEquiv (Sum.inr true)) (T ψ))
      (Y.bdryEquiv (Sum.inr false)) (T' ψ')
    have hFold : ∀ b, Arrow.mk (F' (Y.bdryEquiv (Sum.inl b))).1 = Arrow.mk (X.bdryField b) :=
      fun b => by
        rw [show F' (Y.bdryEquiv (Sum.inl b)) = F₀' (Y.bdryEquiv (Sum.inl b)) by
          simp [F', Function.update_of_ne]]
        exact (Y.bdry_old b).2.2.2.2.2
    let Y₁ : IntervalCut X f r M N U U' ψ ψ' :=
      { collar := Y.collar
        sheet := Y.sheet.withFields F₀ F'
        rest := Y.rest
        cap := Y.cap
        rest_smooth := Y.rest_smooth
        rest_injOn := Y.rest_injOn
        cap_smooth := Y.cap_smooth
        cap_positive := Y.cap_positive
        cap_injective := Y.cap_injective
        overlap := Y.overlap
        cover := Y.cover
        bulkEquiv := Y.bulkEquiv
        bdryEquiv := Y.bdryEquiv
        bulk_old := Y.bulk_old
        bdry_old := fun b => ⟨(Y.bdry_old b).1, (Y.bdry_old b).2.1, (Y.bdry_old b).2.2.1,
          (Y.bdry_old b).2.2.2.1, (Y.bdry_old b).2.2.2.2.1, hFold b⟩
        bdry_new := Y.bdry_new
        upper_field := ⟨hu1, hu2, hu3, by
          show Arrow.mk (F' (Y.bdryEquiv (Sum.inr true))).1 = _
          rw [show F' (Y.bdryEquiv (Sum.inr true)) = T ψ by
            simp [F']]
          exact hT ψ⟩
        lower_field := ⟨hl1, hl2, hl3, by
          show Arrow.mk (F' (Y.bdryEquiv (Sum.inr false))).1 = _
          rw [show F' (Y.bdryEquiv (Sum.inr false)) = T' ψ' by simp [F']]
          exact hT' ψ'⟩
        segment_old := Y.segment_old }
    refine ⟨Y₁, Yd.withFields F₀ F', ⟨Pc.num, Pc.cap, Pc.colour, Pc.coupon, Pc.contMDiffOn_cap,
      Pc.cap_injective, Pc.cap_positive, Pc.mark, Pc.mark_unique⟩, glue, W, G ψ ψ', hH, hN,
      (hL F₀ F' _).2 (hG ψ ψ').symm, rfl⟩
  refine ⟨fun h => ?_, fun h => huniq ψ ψ' _ _ h hval⟩
  subst h
  exact hval

end DefectTQFT.FRS

end
