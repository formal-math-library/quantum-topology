/-
Maps into homotopy fibre products as maps into strict fibres.
-/
import Canon.HigherCat.DwyerKan.Witnesses.FibrewiseEquivalence
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Strict fibres

Let a Kan fibration be weakly equivalent to a map `f`, and let `g` start at a weakly contractible
space, with a point over a chosen point of the base of the fibration.  Then the fibre over this
point is the homotopy fibre product of `f` and `g`: maps into the homotopy fibre product are, up
to homotopy, strict maps with constant paths, and homotopies between such lift to homotopies
constant on the base.  A homotopy of strict maps into the homotopy fibre product of the fibration
with any map can itself be made strict, with a family of points of the other leg as its ends.

## Main results

* `HigherCat.exists_fibre_lift`: **strict representatives.**
* `HigherCat.exists_fibre_homotopy`: **homotopies constant on the base.**
* `HigherCat.exists_strict_lift`, `exists_strict_homotopy`: **maps and homotopies with ends in
  the other leg.**
* `HigherCat.exists_strict_homotopy_along`: **strict homotopies along given ones.**
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {S P L Q U W : SSet.{u}} [SSet.KanComplex S] [SSet.KanComplex P] [SSet.KanComplex L]
  [SSet.KanComplex Q] [SSet.KanComplex U] {q : S ⟶ P} [Fibration q] {Φ : S ⟶ L}
  (hΦ : IsWeakEquivalence Φ) {Φ₀ : P ⟶ Q} (hΦ₀ : IsWeakEquivalence Φ₀) {f : L ⟶ Q}
  (hc : q ≫ Φ₀ = Φ ≫ f) {g : U ⟶ Q} (hU : IsWeakEquivalence (toUnit U)) {p : P _⦋0⦌}
  {w : U _⦋0⦌} (hpw : Φ₀.app (op ⦋0⦌) p = g.app (op ⦋0⦌) w)

omit [SSet.KanComplex P] [SSet.KanComplex U] in
/-- A point at the ends of a map over a point of the other leg. -/
theorem const_comp_point {A B C : SSet.{u}} {a : W ⟶ A} {φ : A ⟶ B} {f : B ⟶ C} {q : A ⟶ P}
    {Φ₀ : P ⟶ C} {g : U ⟶ C} (hc : q ≫ Φ₀ = φ ≫ f) (hpw : Φ₀.app (op ⦋0⦌) p = g.app (op ⦋0⦌) w)
    (ha : a ≫ q = SSet.const p) : (a ≫ φ) ≫ f = SSet.const w ≫ g := by
  rw [Category.assoc, ← hc, ← Category.assoc, ha, SSet.const_comp, SSet.const_comp, hpw]

include hΦ hΦ₀ hc hU hpw in
/-- The fibre over the point is weakly equivalent to the homotopy fibre product. -/
theorem isWeakEquivalence_fibreToHoPullback :
    IsWeakEquivalence (hoPullback.lift (const_comp_point (a := pullback.fst q (SSet.const p))
      hc hpw ((pullback.condition (f := q) (g := (SSet.const p : Δ[0] ⟶ P))).trans
        (SSet.comp_const _ _)))) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq := IsPullback.of_hasPullback q (SSet.const p : Δ[0] ⟶ P)
  have h₁ := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hw : IsWeakEquivalence (SSet.const w : Δ[0] ⟶ U) := by
    refine hU.of_comp_right ?_
    rw [toUnit_unique (SSet.const w ≫ toUnit U) (toUnit Δ[0])]
    exact isWeakEquivalence_toUnit_stdSimplex_zero
  have hg : (SSet.const p : Δ[0] ⟶ P) ≫ Φ₀ = SSet.const w ≫ g := by
    rw [SSet.const_comp, SSet.const_comp, hpw]
  have e : hoPullback.lift sq.w ≫ hoPullback.map Φ (SSet.const w) Φ₀ hc hg =
      hoPullback.lift (const_comp_point (a := pullback.fst q (SSet.const p))
        hc hpw ((pullback.condition (f := q) (g := (SSet.const p : Δ[0] ⟶ P))).trans
          (SSet.comp_const _ _))) := by
    rw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ rfl (SSet.comp_const _ _)
  rw [← e]
  exact h₁.comp (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hΦ hw hΦ₀ hc hg)

include hΦ hΦ₀ hU in
/-- **Strict representatives**: every map to the homotopy fibre product is homotopic to a map
into the fibre over the point, with constant paths. -/
theorem exists_fibre_lift (x : W ⟶ hoPullback f g) :
    ∃ (j : W ⟶ S) (hj : j ≫ q = SSet.const p),
      HomotopyClass.mk (hoPullback.lift (const_comp_point hc hpw hj)) = HomotopyClass.mk x := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq := IsPullback.of_hasPullback q (SSet.const p : Δ[0] ⟶ P)
  have := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback q (SSet.const p : Δ[0] ⟶ P)) :=
    isFibrant_of_fibration (pullback.snd q (SSet.const p))
  have : SSet.KanComplex (hoPullback f g) := kanComplex_hoPullback f g
  obtain ⟨r, -, hr⟩ :=
    (isWeakEquivalence_fibreToHoPullback hΦ hΦ₀ hc hU hpw).exists_homotopyInverse
  have hj : ((x ≫ r) ≫ pullback.fst q (SSet.const p)) ≫ q = SSet.const p := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  refine ⟨_, hj, Eq.trans ?_ ((HomotopyClass.mk_comp_congr_right x hr).trans
    (congrArg HomotopyClass.mk (Category.comp_id x)))⟩
  rw [← Category.assoc, hoPullback.comp_lift]
  exact congrArg HomotopyClass.mk (hoPullback.lift_congr _ (Category.assoc _ _ _)
    (SSet.comp_const _ _).symm)

include hΦ hΦ₀ hU in
/-- **Homotopies constant on the base**: two maps into the fibre with homotopic images are
homotopic in the fibre. -/
theorem exists_fibre_homotopy {j j' : W ⟶ S} (hj : j ≫ q = SSet.const p)
    (hj' : j' ≫ q = SSet.const p)
    (h : HomotopyClass.mk (hoPullback.lift (const_comp_point hc hpw hj)) =
      HomotopyClass.mk (hoPullback.lift (const_comp_point hc hpw hj'))) :
    ∃ G : W ⊗ Δ[1] ⟶ S, SSet.ι₀ ≫ G = j ∧ SSet.ι₁ ≫ G = j' ∧ G ≫ q = SSet.const p := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq := IsPullback.of_hasPullback q (SSet.const p : Δ[0] ⟶ P)
  have := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback q (SSet.const p : Δ[0] ⟶ P)) :=
    isFibrant_of_fibration (pullback.snd q (SSet.const p))
  have : SSet.KanComplex (hoPullback f g) := kanComplex_hoPullback f g
  let t : W ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from W
  have hl : ∀ (a : W ⟶ S) (ha : a ≫ q = SSet.const p),
      pullback.lift a t (ha.trans (SSet.comp_const t p).symm) ≫ hoPullback.lift
        (const_comp_point (a := pullback.fst q (SSet.const p)) hc hpw
          ((pullback.condition (f := q) (g := (SSet.const p : Δ[0] ⟶ P))).trans
            (SSet.comp_const _ _))) =
      hoPullback.lift (const_comp_point hc hpw ha) := fun a ha ↦ by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by rw [pullback.lift_fst_assoc]) (SSet.comp_const _ _)
  obtain ⟨r, hr, -⟩ :=
    (isWeakEquivalence_fibreToHoPullback hΦ hΦ₀ hc hU hpw).exists_homotopyInverse
  rw [← hl j hj, ← hl j' hj'] at h
  have e := HomotopyClass.mk_comp_congr_left h r
  rw [Category.assoc, Category.assoc, HomotopyClass.mk_comp_congr_right _ hr,
    HomotopyClass.mk_comp_congr_right _ hr, Category.comp_id, Category.comp_id] at e
  obtain ⟨H⟩ := nonempty_homotopy_of_homotopyClass_mk_eq e
  refine ⟨H.h ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · rw [← Category.assoc, H.h₀, pullback.lift_fst]
  · rw [← Category.assoc, H.h₁, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

omit [SSet.KanComplex Q] in
/-- **Maps with ends in the other leg**: every map into the homotopy fibre product of a fibration
with a map is homotopic to a strict one. -/
theorem exists_strict_lift {k : U ⟶ P} (y : W ⟶ hoPullback q k) :
    ∃ (x : W ⟶ S) (a : W ⟶ U) (ha : x ≫ q = a ≫ k),
      HomotopyClass.mk (hoPullback.lift ha) = HomotopyClass.mk y := by
  have sq := IsPullback.of_hasPullback q k
  have := fibration_of_isPullback sq
  have : SSet.KanComplex (pullback q k) := isFibrant_of_fibration (pullback.snd q k)
  have : SSet.KanComplex (hoPullback q k) := kanComplex_hoPullback q k
  obtain ⟨r, -, hr⟩ :=
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).exists_homotopyInverse
  refine ⟨(y ≫ r) ≫ pullback.fst q k, (y ≫ r) ≫ pullback.snd q k, by
    rw [Category.assoc, pullback.condition, ← Category.assoc], ?_⟩
  refine Eq.trans ?_ ((HomotopyClass.mk_comp_congr_right y hr).trans
    (congrArg HomotopyClass.mk (Category.comp_id y)))
  exact congrArg HomotopyClass.mk ((hoPullback.comp_lift _ _).symm.trans (Category.assoc _ _ _))

omit [SSet.KanComplex S] [SSet.KanComplex P] [SSet.KanComplex U] [SSet.KanComplex Q] in
/-- **Strict homotopies along given ones**: a homotopy of strict maps into the homotopy fibre
product of a fibration with a map is moved, with its ends fixed, to a strict homotopy with the
same points of the other leg. -/
theorem exists_strict_homotopy_along {k : U ⟶ P} {x x' : W ⟶ S} {a a' : W ⟶ U}
    (ha : x ≫ q = a ≫ k) (ha' : x' ≫ q = a' ≫ k) (H' : Δ[1] ⊗ W ⟶ hoPullback q k)
    (hH₀ : pathSpace.incl W 0 ≫ H' = hoPullback.lift ha)
    (hH₁ : pathSpace.incl W 1 ≫ H' = hoPullback.lift ha') :
    ∃ (G : Δ[1] ⊗ W ⟶ S) (M : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ S),
      pathSpace.incl W 0 ≫ G = x ∧ pathSpace.incl W 1 ≫ G = x' ∧
      G ≫ q = (H' ≫ hoPullback.snd q k) ≫ k ∧
      SSet.ι₀ ≫ M = H' ≫ hoPullback.fst q k ∧ SSet.ι₁ ≫ M = G ∧
      ∀ v, pathSpace.incl W v ▷ Δ[1] ≫ M =
        fst _ _ ≫ pathSpace.incl W v ≫ H' ≫ hoPullback.fst q k := by
  let F := H' ≫ hoPullback.fst q k
  let T : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ P :=
    (β_ _ _).hom ≫ MonoidalClosed.uncurry (H' ≫ hoPullback.path q k)
  let j : (∂Δ[1] : SSet.{u}) ⊗ W ⟶ Δ[1] ⊗ W :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ W
  have hend : ∀ (v : Fin 2) {y : W ⟶ S} {b : W ⟶ U} (hb : y ≫ q = b ≫ k),
      pathSpace.incl W v ≫ H' = hoPullback.lift hb →
        pathSpace.incl W v ▷ Δ[1] ≫ fst _ _ ≫ F ≫ q = pathSpace.incl W v ▷ Δ[1] ≫ T := by
    intro v y b hb e
    have e₁ : pathSpace.incl W v ≫ F ≫ q = y ≫ q := by
      rw [← Category.assoc, show pathSpace.incl W v ≫ F = y from
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (hoPullback.lift_fst _))]
    have e₂ : MonoidalClosed.uncurry (pathSpace.incl W v ≫ H' ≫ hoPullback.path q k) =
        snd _ _ ≫ y ≫ q := by
      rw [← Category.assoc, e, hoPullback.lift_path]
      exact (congrArg MonoidalClosed.uncurry
        ((MonoidalClosed.curry_natural_left (y ≫ q) (snd Δ[1] P)).symm)).trans
          ((MonoidalClosed.uncurry_curry _).trans (whiskerLeft_snd _ _))
    simp only [T]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      e₂, whiskerRight_fst_assoc, e₁]
    simp
  have htop : (fst _ _ ≫ j ≫ F) ≫ q = j ▷ Δ[1] ≫ T := by
    let L₁ : Δ[1] ⊗ (W ⊗ Δ[1]) ⟶ P := (α_ _ _ _).inv ≫ fst _ _ ≫ F ≫ q
    let L₂ : Δ[1] ⊗ (W ⊗ Δ[1]) ⟶ P := (α_ _ _ _).inv ≫ T
    have hi : ∀ v, pathSpace.incl (W ⊗ Δ[1]) v ≫ (α_ _ _ _).inv =
        pathSpace.incl W v ▷ Δ[1] := fun v ↦ by
      refine CartesianMonoidalCategory.hom_ext _ _
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [pathSpace.incl, SSet.comp_const]
    have e : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (W ⊗ Δ[1]) ≫ L₁ =
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (W ⊗ Δ[1]) ≫ L₂ := by
      rw [boundary_ι_whiskerRight_comp, boundary_ι_whiskerRight_comp,
        show pathSpace.incl _ 0 ≫ L₁ = pathSpace.incl _ 0 ≫ L₂ from
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hi 0))).trans
            ((hend 0 ha hH₀).trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (hi 0))).symm),
        show pathSpace.incl _ 1 ≫ L₁ = pathSpace.incl _ 1 ≫ L₂ from
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hi 1))).trans
            ((hend 1 ha' hH₁).trans ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (hi 1))).symm)]
    have hj : j ▷ Δ[1] = (α_ _ _ _).hom ≫
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (W ⊗ Δ[1]) ≫ (α_ _ _ _).inv :=
      MonoidalCategory.whiskerRight_tensor_symm _ _ _
    rw [Category.assoc, Category.assoc, ← whiskerRight_fst_assoc, hj]
    simp only [Category.assoc]
    exact congrArg ((α_ _ _ _).hom ≫ ·) e
  have : Mono j := ⟨fun s t e ↦ CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).1
      (by simpa [j] using congrArg (· ≫ fst _ _) e))
    (by simpa [j] using congrArg (· ≫ snd _ _) e)⟩
  obtain ⟨G, hG, hGj, hG0⟩ := exists_lift_cylinder_of_mono j T (fst _ _ ≫ j ≫ F) 0 F (p := q) htop
    (by
      rw [show lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ T =
        pathSpace.incl _ 0 ≫ MonoidalClosed.uncurry (H' ≫ hoPullback.path q k) from
          (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
            (CartesianMonoidalCategory.hom_ext _ _
              (by simp only [Category.assoc, braiding_hom_fst, lift_snd, pathSpace.incl, lift_fst])
              (by simp only [Category.assoc, braiding_hom_snd, lift_fst, pathSpace.incl,
                lift_snd]))), ← pathSpace.comp_ev]
      simp only [F, Category.assoc, hoPullback.condition₀])
    (by simp)
  let G' : Δ[1] ⊗ W ⟶ S := SSet.ι₁ ≫ G
  have hjG : j ≫ G' = j ≫ F := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (SSet.ι₁_comp j)).trans
      ((Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) hGj).trans ?_)))
    simp [SSet.ι₁]
  obtain ⟨hG₀, hG₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (hjG.trans (boundary_ι_whiskerRight_comp F))
  have hi : ∀ v, pathSpace.incl (W ⊗ Δ[1]) v ≫ (α_ _ _ _).inv =
      pathSpace.incl W v ▷ Δ[1] := fun v ↦ by
    refine CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_ <;> simp [pathSpace.incl, SSet.comp_const]
  have hside : ∀ v, pathSpace.incl W v ▷ Δ[1] ≫ G =
      fst _ _ ≫ pathSpace.incl W v ≫ F := by
    have hj : j ▷ Δ[1] = (α_ _ _ _).hom ≫
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (W ⊗ Δ[1]) ≫ (α_ _ _ _).inv :=
      MonoidalCategory.whiskerRight_tensor_symm _ _ _
    have hGj' := hGj
    rw [← whiskerRight_fst_assoc, hj] at hGj'
    simp only [Category.assoc, cancel_epi] at hGj'
    obtain ⟨h₀, h₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
      (hGj'.trans (boundary_ι_whiskerRight_comp _))
    intro v
    rw [← whiskerRight_fst_assoc, ← hi v, Category.assoc, Category.assoc]
    fin_cases v
    exacts [h₀, h₁]
  refine ⟨G', G, ?_, ?_, ?_, (by simpa [SSet.ι₀] using hG0), rfl, hside⟩
  · rw [hG₀, ← Category.assoc, hH₀, hoPullback.lift_fst]
  · rw [hG₁, ← Category.assoc, hH₁, hoPullback.lift_fst]
  · rw [Category.assoc, hG, Category.assoc, hoPullback.condition₁, ← Category.assoc H',
      pathSpace.comp_ev]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (CartesianMonoidalCategory.hom_ext _ _
        (by simp only [Category.assoc, braiding_hom_fst, lift_snd, pathSpace.incl, lift_fst,
          SSet.ι₁])
        (by simp only [Category.assoc, braiding_hom_snd, lift_fst, pathSpace.incl, lift_snd,
          SSet.ι₁])))

omit [SSet.KanComplex Q] in
/-- **Homotopies with ends in the other leg**: two strict maps into the homotopy fibre product of a
fibration with a map which are homotopic there are homotopic by a strict homotopy. -/
theorem exists_strict_homotopy {k : U ⟶ P} {x x' : W ⟶ S} {a a' : W ⟶ U}
    (ha : x ≫ q = a ≫ k) (ha' : x' ≫ q = a' ≫ k)
    (h : HomotopyClass.mk (hoPullback.lift ha) = HomotopyClass.mk (hoPullback.lift ha')) :
    ∃ (G : W ⊗ Δ[1] ⟶ S) (d : W ⊗ Δ[1] ⟶ U), SSet.ι₀ ≫ G = x ∧ SSet.ι₁ ≫ G = x' ∧
      G ≫ q = d ≫ k ∧ SSet.ι₀ ≫ d = a ∧ SSet.ι₁ ≫ d = a' := by
  have : SSet.KanComplex (hoPullback q k) := kanComplex_hoPullback q k
  obtain ⟨H⟩ := nonempty_homotopy_of_homotopyClass_mk_eq h
  let H' : Δ[1] ⊗ W ⟶ hoPullback q k := (β_ _ _).hom ≫ H.h
  have hι₀ : (SSet.ι₀ : W ⟶ W ⊗ Δ[1]) ≫ (β_ _ _).hom = pathSpace.incl W 0 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.ι₀, pathSpace.incl]
  have hι₁ : (SSet.ι₁ : W ⟶ W ⊗ Δ[1]) ≫ (β_ _ _).hom = pathSpace.incl W 1 := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.ι₁, pathSpace.incl]
  have hH₀ : pathSpace.incl W 0 ≫ H' = hoPullback.lift ha := by
    rw [← hι₀, Category.assoc, SymmetricCategory.symmetry_assoc]; exact H.h₀
  have hH₁ : pathSpace.incl W 1 ≫ H' = hoPullback.lift ha' := by
    rw [← hι₁, Category.assoc, SymmetricCategory.symmetry_assoc]; exact H.h₁
  obtain ⟨G, -, hG₀, hG₁, hG, -⟩ := exists_strict_homotopy_along ha ha' H' hH₀ hH₁
  refine ⟨(β_ W Δ[1]).hom ≫ G, (β_ W Δ[1]).hom ≫ H' ≫ hoPullback.snd q k, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hι₀, hG₀]
  · rw [← Category.assoc, hι₁, hG₁]
  · rw [Category.assoc, hG]
    simp only [Category.assoc]
  · rw [← Category.assoc, hι₀, ← Category.assoc, hH₀, hoPullback.lift_snd]
  · rw [← Category.assoc, hι₁, ← Category.assoc, hH₁, hoPullback.lift_snd]

end HigherCat
