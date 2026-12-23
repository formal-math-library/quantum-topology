import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere
import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.ShiftLink
import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.SuspensionLink
import Canon.Lemmas.ComplementaryLemmas.TransitiveSphere.Tautological

/-!
# Tests for the morphisms of a transitive representation
-/

namespace ComplementaryLemmas.TransitiveSphereSanity

open CategoryTheory MonoidalCategory OrthogonalSpectrum OrthogonalEmbeddingSpace
open scoped OnePoint

/-- `r(∞)` is the base point. -/
theorem r_infty {G : Type} [Group G] [TopologicalSpace G] {V : GInnerProductSpace.{0, 0} G}
    {v : Metric.sphere (0 : V) 1} (M : TransitiveSphereMorphisms V v) :
    M.r ∞ = SemifreeLevel.base V (complementRep V v).act :=
  (M.T_suspensionPoint ∞).symm.trans (M.T.f_base ⟨V⟩)

/-- `r(0)` is the base point. -/
theorem r_zero {G : Type} [Group G] [TopologicalSpace G] {V : GInnerProductSpace.{0, 0} G}
    {v : Metric.sphere (0 : V) 1} (M : TransitiveSphereMorphisms V v) :
    M.r (0 : V) = SemifreeLevel.base V (complementRep V v).act :=
  eq_base_of_forall_pos M.r.continuous fun t ht => by
    rw [← M.r_smul 1 t ht, map_one]
    rfl

/-- The conditions determine the four maps. -/
theorem subsingleton : ∀ (G : Type) [Group G] [TopologicalSpace G]
    (V : GInnerProductSpace.{0, 0} G) (v : Metric.sphere (0 : V) 1),
    Subsingleton (TransitiveSphereMorphisms V v) := by
  intro G _ _ V v
  refine ⟨fun M N => ?_⟩
  have hr : M.r = N.r := by
    refine ContinuousMap.ext fun x => ?_
    induction x using OnePoint.rec with
    | infty => rw [r_infty M, r_infty N]
    | coe w =>
      obtain ⟨g, t, ht, rfl⟩ := exists_eq_act_smul M.transitive w
      rcases ht.eq_or_lt with rfl | h
      · rw [zero_smul, map_zero, r_zero M, r_zero N]
      · rw [M.r_smul g t h, N.r_smul g t h]
  have hT : M.T = N.T := embeddingSuspension_hom_ext fun x => by
    rw [M.T_suspensionPoint, N.T_suspensionPoint, hr]
  have hi : M.i = N.i :=
    semifreeLevel_hom_ext (V := ⟨complement V v⟩) (M.i_unit.trans N.i_unit.symm)
  have ha : M.a = N.a := semifreeLevel_hom_ext (V := ⟨V⟩) (M.a_unit.trans N.a_unit.symm)
  cases M
  cases N
  congr

/-- In coordinates, the shift by a line is the shift `sh_1`. -/
theorem nonempty_shift_iso (X : CoordinateFreeOrthogonalSpectrum.{0}) :
    Nonempty (CoordinateFreeOrthogonalSpectrum.toOrthogonalSpectrum.obj
      (shift ⟨ℝ⟩ X) ≅
        (shiftFunctor 1).obj (CoordinateFreeOrthogonalSpectrum.toOrthogonalSpectrum.obj X)) :=
  ⟨TransitiveSphere.shiftIso X⟩

/-- In coordinates, `Σ^∞_+ L_{G,V}` is the suspension spectrum of the semifree spaces of `V`. -/
theorem exists_semifreeSuspension {G : Type} [Group G] {k : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) :
    ∃ S : SemifreeSuspension.{0} ρ, S.spectrum =
      CoordinateFreeOrthogonalSpectrum.toOrthogonalSpectrum.obj
        (embeddingSuspension (V := CoordinateFreeOrthogonalSpectrum.euclid k)
          (CoordinateFreeOrthogonalSpectrum.isometryForm ρ)) :=
  ⟨TransitiveSphere.semifreeSuspension ρ, rfl⟩

variable {G : Type} [Group G] [TopologicalSpace G] {V : GInnerProductSpace.{0, 0} G}
  {v : Metric.sphere (0 : V) 1}

/-- The morphisms exist for every faithful representation of a compact group that is transitive
on the unit sphere. -/
noncomputable def ofCompact [CompactSpace G] (hf : Function.Injective V.act)
    (ht : ∀ w : V, ‖w‖ = 1 → ∃ g, V.act g v = w) : TransitiveSphereMorphisms V v where
  faithful := hf
  transitive := ht
  r := ⟨radialMap ht, continuous_radialMap ht⟩
  r_smul g _ h := radialMap_smul ht g h
  T := radialMorphism ht
  T_suspensionPoint := radialMorphism_suspensionPoint ht
  i := psiMorphism
  i_unit := SemifreeLevel.lift_unit _ _ psiPoint_fixed
  a := zeroMorphism
  a_unit := SemifreeLevel.lift_unit _ _ suspensionPoint_zero_fixed

/-- `r(v) = (0, incl)·H`: at `t = 1` the vector `(t² - 1)/t · v` vanishes. -/
theorem r_self (M : TransitiveSphereMorphisms V v) :
    M.r (v : V) = Quot.mk _ (OnePoint.some ⟨((complement V v).subtypeL, 0), fun _ => rfl,
      fun _ => inner_zero_right _⟩) := by
  have h := M.r_smul 1 1 one_pos
  rw [one_smul, map_one, LinearIsometryEquiv.coe_one, id_eq] at h
  rw [h]
  refine congrArg (fun z => Quot.mk _ (OnePoint.some z)) (Subtype.ext (Prod.ext ?_ ?_))
  · refine ContinuousLinearMap.ext fun x => ?_
    change V.act 1 x = x
    rw [map_one]
    rfl
  · change ((1 ^ 2 - 1 : ℝ) / 1) • V.act 1 v = 0
    norm_num

/-- `r` is a `G`-map. -/
theorem r_equivariant (M : TransitiveSphereMorphisms V v) (g : G) (x : OnePoint V) :
    M.r (OnePoint.map (V.act g) x) =
      (semifreeLevelSpectrum (V := ⟨complement V v⟩) (complementRep V v).act).act ⟨V⟩ ⟨V⟩ (M.r x)
        (LinearIsometryEquivCat.toOrthogonalEmbeddingCat.map
          (show (⟨V⟩ : LinearIsometryEquivCat.{0}) ⟶ ⟨V⟩ from V.act g)) := by
  have h : ∀ x, M.r x = radialMap M.transitive x := fun x => by
    induction x using OnePoint.rec with
    | infty => exact r_infty M
    | coe w =>
      obtain ⟨g, t, ht, rfl⟩ := exists_eq_act_smul M.transitive w
      rcases ht.eq_or_lt with rfl | h
      · rw [zero_smul, map_zero, r_zero M, radialMap_zero]
      · rw [M.r_smul g t h, radialMap_smul _ g h]
  rw [h, h, radialMap_equivariant]

/-- `r` sends only `0` and `∞` to the base point. -/
theorem r_eq_base_iff (M : TransitiveSphereMorphisms V v) (x : OnePoint V) :
    M.r x = SemifreeLevel.base V (complementRep V v).act ↔ x = (0 : V) ∨ x = ∞ := by
  refine ⟨fun h => ?_, ?_⟩
  · induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      obtain ⟨g, t, ht, rfl⟩ := exists_eq_act_smul M.transitive w
      rcases ht.eq_or_lt with rfl | h'
      · exact Or.inl (by rw [zero_smul, map_zero])
      · rw [M.r_smul g t h'] at h
        exact absurd h (mk_some_ne_base _ _)
  · rintro (rfl | rfl)
    exacts [r_zero M, r_infty M]

/-- The printed formula for `i`: `i(W)` sends `(w, φ)·H` to `((w, 0), (φ ⊕ ℝ) ∘ ψ⁻¹)·G`. -/
theorem i_apply (M : TransitiveSphereMorphisms V v) (W : LinearIsometryEquivCat.{0})
    (p : OrthogonalComplementBundle (complement V v) W.carrier) :
    ∃ q : OrthogonalComplementBundle V (WithLp 2 (W.carrier × ℝ)),
      M.i.f W (Quot.mk _ (OnePoint.some p)) = Quot.mk _ (OnePoint.some q) ∧
        (∀ (x : complement V v) (t : ℝ), q.1.1 (x + t • (v : V)) = WithLp.toLp 2 (p.1.1 x, t)) ∧
        q.1.2 = WithLp.toLp 2 (p.1.2, 0) := by
  have e : (Quot.mk _ (OnePoint.some p) : SemifreeLevel W.carrier (complementRep V v).act) =
      (SemifreeLevel.unit (complementRep V v).act).act (OnePoint.some p) :=
    (SemifreeLevel.unit_act (OnePoint.some p)).symm
  have h := M.i.f_act ⟨complement V v⟩ W (SemifreeLevel.unit _) (OnePoint.some p)
  rw [M.i_unit] at h
  rw [e]
  refine ⟨_, h, fun x t => ?_, ?_⟩
  · have hx : (psi V v).symm (x + t • (v : V)) = WithLp.toLp 2 (x, t) :=
      (psi V v).symm_apply_eq.2 rfl
    change WithLp.toLp 2 (p.1.1 ((psi V v).symm (x + t • (v : V))).fst,
      ((psi V v).symm (x + t • (v : V))).snd) = _
    rw [hx]
    rfl
  · change WithLp.toLp 2 (p.1.1 0, (0 : ℝ)) + WithLp.toLp 2 (p.1.2, (0 : ℝ)) = _
    rw [map_zero, ← WithLp.toLp_add, Prod.mk_add_mk, zero_add, add_zero]

/-- The composite of `a` and `T` is the morphism onto the base points. -/
theorem T_a (M : TransitiveSphereMorphisms V v) (W : LinearIsometryEquivCat.{0})
    (x : SemifreeLevel W.carrier V.act) :
    M.T.f W (M.a.f W x) = SemifreeLevel.base W.carrier (complementRep V v).act := by
  obtain ⟨y⟩ := x
  have e : (Quot.mk _ y : SemifreeLevel W.carrier V.act) = (SemifreeLevel.unit V.act).act y :=
    (SemifreeLevel.unit_act y).symm
  have h := M.a.f_act ⟨V⟩ W (SemifreeLevel.unit V.act) y
  have h' := M.T.f_act ⟨V⟩ W (suspensionPoint V.act (0 : V)) y
  rw [M.a_unit] at h
  rw [M.T_suspensionPoint, r_zero M] at h'
  rw [e]
  exact (congrArg (M.T.f W) h).trans h'

/-- The main case of the source: `O(n)` acts on `ℝⁿ` faithfully and transitively on the unit
sphere, so that the morphisms exist for every unit vector. -/
theorem nonempty_tautological (n : ℕ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Nonempty (TransitiveSphereMorphisms (tautological n) v) :=
  have := Matrix.compactSpace_orthogonalGroup n
  ⟨ofCompact (CoordinateFreeOrthogonalSpectrum.orthogonalIsometry n).injective
    (exists_tautological_act_eq v)⟩

/-- Non-example: the trivial group is not transitive on the unit circle of `ℂ`. -/
theorem isEmpty_trivial (v : Metric.sphere (0 : ℂ) 1) : IsEmpty (TransitiveSphereMorphisms
    ({ carrier := ℂ, act := 1, continuous_act := fun _ => continuous_const } :
      GInnerProductSpace.{0, 0} Unit) v) := by
  refine ⟨fun M => ?_⟩
  have hv : ‖(v : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  obtain ⟨g, hg⟩ := M.transitive (-(v : ℂ)) ((norm_neg _).trans hv)
  have h : (v : ℂ) = -v := hg
  rw [self_eq_neg.1 h, norm_zero] at hv
  exact zero_ne_one hv

end ComplementaryLemmas.TransitiveSphereSanity
