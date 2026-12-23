import Canon.Lemmas.ComplementaryLemmas.GeneralizedEllipticCurve.TwoGonAction
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-!
# Two lines that meet in two points are complete
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  MvPolynomial

noncomputable section

namespace ComplementaryLemmas

namespace TwoGon

variable {K : Type u} [CommRing K] {m : ℕ} {T T' : Over (Spec (.of K))}

/-- The point `(a, 0)` of the node. -/
def firstLine (a : Γ(T.left, ⊤)) : T ⟶ node K m :=
  nodePoint a 0 (mul_zero _) (by rw [zero_pow m.succ_ne_zero, mul_zero])

/-- The point `(0, b)` of the node. -/
def secondLine (b : Γ(T.left, ⊤)) : T ⟶ node K m :=
  nodePoint 0 b (by rw [zero_pow m.succ_ne_zero, zero_mul]) (zero_mul _)

theorem coord_firstLine_zero (a : Γ(T.left, ⊤)) :
    solutions.coord (firstLine (K := K) (m := m) a) 0 = a := solutions.coord_mk _ _ 0

theorem coord_firstLine_one (a : Γ(T.left, ⊤)) :
    solutions.coord (firstLine (K := K) (m := m) a) 1 = 0 := solutions.coord_mk _ _ 1

theorem coord_secondLine_zero (b : Γ(T.left, ⊤)) :
    solutions.coord (secondLine (K := K) (m := m) b) 0 = 0 := solutions.coord_mk _ _ 0

theorem coord_secondLine_one (b : Γ(T.left, ⊤)) :
    solutions.coord (secondLine (K := K) (m := m) b) 1 = b := solutions.coord_mk _ _ 1

theorem comp_firstLine (ρ : T' ⟶ T) (a : Γ(T.left, ⊤)) :
    ρ ≫ firstLine (K := K) (m := m) a = firstLine (ρ.left.appTop a) :=
  node_ext (by rw [solutions.coord_comp, coord_firstLine_zero, coord_firstLine_zero])
    (by rw [solutions.coord_comp, coord_firstLine_one, coord_firstLine_one, map_zero])

theorem comp_secondLine (ρ : T' ⟶ T) (b : Γ(T.left, ⊤)) :
    ρ ≫ secondLine (K := K) (m := m) b = secondLine (ρ.left.appTop b) :=
  node_ext (by rw [solutions.coord_comp, coord_secondLine_zero, coord_secondLine_zero, map_zero])
    (by rw [solutions.coord_comp, coord_secondLine_one, coord_secondLine_one])

theorem toNode_onComponent_false (t : Γ(T.left, ⊤)ˣ) :
    toNode (K := K) m (onComponent false t) = firstLine (t : Γ(T.left, ⊤)) :=
  node_ext (by
      rw [coord_toNode_zero, coord_firstLine_zero]
      exact (congrArg _ (sub_zero 1)).trans (mul_one _))
    (by
      rw [coord_toNode_one, coord_firstLine_one]
      exact mul_zero _)

theorem toNode_onComponent_true (t : Γ(T.left, ⊤)ˣ) :
    toNode (K := K) m (onComponent true t) = secondLine (↑t⁻¹ : Γ(T.left, ⊤)) :=
  node_ext (by
      rw [coord_toNode_zero, coord_secondLine_zero]
      exact (congrArg _ (sub_self 1)).trans (mul_zero _))
    (by
      rw [coord_toNode_one, coord_secondLine_one]
      exact mul_one _)

theorem firstLine_comp_chart (t : Γ(T.left, ⊤)ˣ) (b : Bool) :
    firstLine (t : Γ(T.left, ⊤)) ≫ chart K m b =
      secondLine (↑t⁻¹ : Γ(T.left, ⊤)) ≫ chart K m !b := by
  rw [← toNode_onComponent_false, toNode_comp_chart, ← toNode_onComponent_true]
  congr 2
  exact (onComponent_mul false true t 1).trans (congrArg _ (mul_one t))

/-- A point with values in a field is on one of the two lines. -/
theorem eq_firstLine_or_eq_secondLine [IsDomain Γ(T.left, ⊤)] (f : T ⟶ node K m) :
    f = firstLine (solutions.coord f 0) ∨ f = secondLine (solutions.coord f 1) := by
  rcases mul_eq_zero.1 (pow_mul_coord f) with h | h
  · exact Or.inr (node_ext ((eq_zero_of_pow_eq_zero h).trans (coord_secondLine_zero _).symm)
      (coord_secondLine_one _).symm)
  · exact Or.inl (node_ext (coord_firstLine_zero _).symm
      (h.trans (coord_firstLine_one _).symm))

/-- A point of a chart with values in the field of fractions of a valuation ring comes from a point
of a chart with values in the valuation ring. -/
theorem exists_extension (ρ : T' ⟶ T) (hf : IsField Γ(T'.left, ⊤))
    (hv : ∀ t : Γ(T'.left, ⊤)ˣ, (∃ a, ρ.left.appTop a = t) ∨ ∃ a, ρ.left.appTop a = ↑t⁻¹)
    (b : Bool) (f : T' ⟶ node K m) : ∃ (c : Bool) (g : T ⟶ node K m),
      ρ ≫ g ≫ chart K m c = f ≫ chart K m b := by
  have := hf.isDomain
  have hu (a : Γ(T'.left, ⊤)) : a = 0 ∨ ∃ t : Γ(T'.left, ⊤)ˣ, t = a := by
    by_cases h : a = 0
    · exact Or.inl h
    · obtain ⟨c, hc⟩ := hf.mul_inv_cancel h
      exact Or.inr ⟨.mkOfMulEqOne a c hc, rfl⟩
  rcases eq_firstLine_or_eq_secondLine f with h | h
  · rw [h]
    rcases hu (solutions.coord f 0) with h0 | ⟨t, ht⟩
    · refine ⟨b, firstLine 0, ?_⟩
      rw [← Category.assoc, comp_firstLine, map_zero, h0]
    · rw [← ht]
      rcases hv t with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨b, firstLine a, ?_⟩
        rw [← Category.assoc, comp_firstLine, ha]
      · refine ⟨!b, secondLine a, ?_⟩
        rw [← Category.assoc, comp_secondLine, ha, firstLine_comp_chart]
  · rw [h]
    rcases hu (solutions.coord f 1) with h0 | ⟨t, ht⟩
    · refine ⟨b, secondLine 0, ?_⟩
      rw [← Category.assoc, comp_secondLine, map_zero, h0]
    · rw [← ht]
      rcases hv t with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine ⟨b, secondLine a, ?_⟩
        rw [← Category.assoc, comp_secondLine, ha]
      · refine ⟨!b, firstLine a, ?_⟩
        rw [← Category.assoc, comp_firstLine, ha, firstLine_comp_chart, inv_inv, Bool.not_not]

/-- Two points of the curve with values in a valuation ring agree if they agree over its field of
fractions. -/
theorem eq_of_comp_eq (ρ : T' ⟶ T) (hρ : Function.Injective ρ.left.appTop)
    (b c : Bool) (f g : T ⟶ node K m)
    (h : ρ ≫ f ≫ chart K m b = ρ ≫ g ≫ chart K m c) :
    f ≫ chart K m b = g ≫ chart K m c := by
  have h₀ {b : Bool} {f g : T ⟶ node K m} (h : ρ ≫ f ≫ chart K m b = ρ ≫ g ≫ chart K m b) :
      f ≫ chart K m b = g ≫ chart K m b := by
    rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
    refine congrArg (· ≫ _) (solutions.hom_ext fun i => hρ ?_)
    exact (solutions.coord_comp ρ f i).symm.trans
      ((congrArg (solutions.coord · i) h).trans (solutions.coord_comp ρ g i))
  rcases Bool.eq_or_eq_not c b with rfl | rfl
  · exact h₀ h
  · have h' := h
    rw [← Category.assoc, ← Category.assoc] at h'
    obtain ⟨x, hx, hx'⟩ := exists_of_comp_chart_eq h'
    have hu : IsUnit (solutions.coord f 0 + solutions.coord f 1) := by
      refine .of_mul_eq_one (solutions.coord g 0 + solutions.coord g 1) (hρ ?_)
      have hc (k : T ⟶ node K m) (i : Fin 2) :
          ρ.left.appTop (solutions.coord k i) = solutions.coord (ρ ≫ k) i :=
        (solutions.coord_comp ρ k i).symm
      rw [map_mul, map_add, map_add, map_one, hc, hc, hc, hc, ← hx, ← hx', coord_toNode_zero,
        coord_toNode_one, coord_toNode_zero, coord_toNode_one]
      have h1 : (x * swapElement _).idem = 1 - x.idem := by
        rw [UnitIdempotent.idem_mul]
        change x.idem + 1 - 2 * x.idem * 1 = _
        ring
      have h2 : (x * swapElement _).unit = x.unit := mul_one _
      rw [h1, h2]
      linear_combination (1 - 2 * x.idem + 2 * x.idem ^ 2) * x.unit.mul_inv +
        (2 - (x.unit : Γ(T'.left, ⊤)) ^ 2 - (↑x.unit⁻¹ : Γ(T'.left, ⊤)) ^ 2) * x.isIdem
    obtain ⟨z, rfl⟩ := exists_toNode_eq f hu
    rw [toNode_comp_chart] at h ⊢
    exact h₀ h

end TwoGon

/-- Schemes of solutions of finitely many equations are of finite presentation. -/
theorem locallyOfFinitePresentation_solutions (K : Type u) [CommRing K] {σ : Type} [Finite σ]
    {s : Set (MvPolynomial σ ℤ)} (hs : s.Finite) :
    LocallyOfFinitePresentation (solutions K s).hom := by
  have : Algebra.FinitePresentation K (EquationAlgebra K s) :=
    .quotient (Submodule.fg_span (hs.image _))
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2 this)

namespace TwoGon

variable (K : Type u) [CommRing K] (m : ℕ)

instance : LocallyOfFinitePresentation (node K m).hom :=
  locallyOfFinitePresentation_solutions K (Set.toFinite {_, _})

instance : LocallyOfFinitePresentation (curve K m).hom :=
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFinitePresentation)
  IsZariskiLocalAtSource.of_openCover (isOverCover_chart K m).openCover fun i => by
    change LocallyOfFinitePresentation ((chart K m i).left ≫ (curve K m).hom)
    rw [Over.w]
    infer_instance

instance : CompactSpace (curve K m).left :=
  have (i : (isOverCover_chart K m).openCover.I₀) :
      CompactSpace ((isOverCover_chart K m).openCover.X i) :=
    inferInstanceAs (CompactSpace (Spec _))
  have : Finite (isOverCover_chart K m).openCover.I₀ := inferInstanceAs (Finite Bool)
  (isOverCover_chart K m).openCover.compactSpace

/-- The functions on the spectrum of a ring. -/
theorem appTop_specMap {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv a) =
      (Scheme.ΓSpecIso (.of B)).inv (φ a) :=
  (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

/-- The curve is complete. -/
instance isProper_hom [IsNoetherianRing K] : IsProper (curve K m).hom := by
  have : IsLocallyNoetherian (curve K m).left :=
    LocallyOfFiniteType.isLocallyNoetherian (curve K m).hom
  have key (S : ValuativeCommSq (curve K m).hom) :
      let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂)
      let ρ : T ⟶ Over.mk S.i₂ :=
        Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))) rfl
      Function.Injective ρ.left.appTop ∧ IsField Γ(T.left, ⊤) ∧
        ∀ t : Γ(T.left, ⊤)ˣ, (∃ a, ρ.left.appTop a = t) ∨ ∃ a, ρ.left.appTop a = ↑t⁻¹ := by
    intro T ρ
    let eR : Γ((Over.mk S.i₂).left, ⊤) ≃+* S.R :=
      (Scheme.ΓSpecIso (.of S.R)).commRingCatIsoToRingEquiv
    let eK : Γ(T.left, ⊤) ≃+* S.K := (Scheme.ΓSpecIso (.of S.K)).commRingCatIsoToRingEquiv
    have h (a : S.R) : ρ.left.appTop (eR.symm a) = eK.symm (algebraMap S.R S.K a) :=
      appTop_specMap _ a
    refine ⟨fun a b hab => ?_, ?_, fun t => ?_⟩
    · rw [← eR.symm_apply_apply a, ← eR.symm_apply_apply b, h, h] at hab
      exact eR.injective (IsFractionRing.injective S.R S.K (eK.symm.injective hab))
    · exact MulEquiv.isField (Field.toIsField S.K) eK.toMulEquiv
    · rcases ValuationRing.isInteger_or_isInteger S.R (eK t) with ⟨a, ha⟩ | ⟨a, ha⟩
      · exact Or.inl ⟨eR.symm a, by rw [h, ha, RingEquiv.symm_apply_apply]⟩
      · refine Or.inr ⟨eR.symm a, ?_⟩
        rw [h, ha, RingEquiv.symm_apply_eq]
        exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, t.mul_inv, map_one])
  refine IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.2 ⟨fun S => ?_, fun S => ?_⟩)
  · obtain ⟨-, hf, hv⟩ := key S
    obtain ⟨b, f, hbf⟩ := (isOverCover_chart K m).exists_comp_eq (R := .of S.K) _
      (Over.homMk (U := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) ≫ S.i₂)) S.i₁
        S.commSq.w)
    obtain ⟨c, g, hg⟩ := exists_extension _ hf hv b f
    exact ⟨⟨(g ≫ chart K m c).left, congrArg CommaMorphism.left (hg.trans hbf),
      Over.w (g ≫ chart K m c)⟩⟩
  · obtain ⟨hρ, -, -⟩ := key S
    refine ⟨fun l l' => ?_⟩
    obtain ⟨b, f, hf⟩ := (isOverCover_chart K m).exists_comp_eq (R := .of S.R) _
      (Over.homMk (U := Over.mk S.i₂) l.l l.fac_right)
    obtain ⟨c, g, hg⟩ := (isOverCover_chart K m).exists_comp_eq (R := .of S.R) _
      (Over.homMk (U := Over.mk S.i₂) l'.l l'.fac_right)
    have h := eq_of_comp_eq _ hρ b c f g (by
      rw [hf, hg]
      exact Over.OverMorphism.ext (l.fac_left.trans l'.fac_left.symm))
    rw [hf, hg] at h
    exact CommSq.LiftStruct.ext (congrArg CommaMorphism.left h)

end TwoGon

end ComplementaryLemmas
