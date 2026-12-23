import Canon.Lemmas.ComplementaryLemmas.ConeFibration
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Rotation
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Equivalence
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Realization
import Canon.Lemmas.AlgebraicTopology.KanRealization.SerreFibration
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval

/-!
# The fibration of the families of cocycles

The realisation of the families of `n`-fold cocycles indexed by the vertices is contractible, and it
is a fibration over the space of linear combinations of points of the `(n + 1)`-sphere. The fibre is
the space of linear combinations of points of the `n`-sphere, and the contraction moves its elements
along their suspensions.

## Main definitions and results

* `ComplementaryLemmas.MultiCocycle.isSerreFibration_differenceMap`: the fibration.
* `ComplementaryLemmas.MultiCocycle.coneFibration`: the fibration with its contraction, and
  `ComplementaryLemmas.MultiCocycle.suspension_coneFibration`.
-/

open CategoryTheory Function Limits MonoidalCategory CartesianMonoidalCategory Simplicial
open CobordismProgram.Realization DeltaGeneratedQuillen
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.MultiCocycle

theorem simplexMap_eq_toTopSimplexMap {X : SSet.{0}} {N : ℕ} (x : X _⦋N⦌)
    (y : stdSimplex ℝ (Fin (N + 1))) : SSet.simplexMap x y = SSet.toTopSimplexMap x y :=
  (SSet.toTopSimplexMap_apply x y).symm

/-- The coordinates of a point of the cylinder over a realisation. -/
theorem exists_cylinder_coordinates {X : SSet.{0}} (e : SSet.toTop.obj X) (t : I) :
    ∃ (N : ℕ) (x : X _⦋N⦌) (τ : (Δ[1] : SSet.{0}) _⦋N⦌) (y : stdSimplex ℝ (Fin (N + 1))),
      (∀ j, 0 < y j) ∧ SSet.simplexMap x y = e ∧
      stdSimplex.map (SSet.stdSimplex.objEquiv τ).toOrderHom y 1 = t ∧
      (prodInterval X).symm (e, t) = SSet.simplexMap (X := X ⊗ Δ[1]) (x, τ) y := by
  obtain ⟨p, y, hy, h⟩ := SSet.exists_cell ((prodInterval X).symm (e, t))
  have h' := (prodInterval X).eq_symm_apply.1 h
  rw [simplexMap_eq_toTopSimplexMap] at h'
  refine ⟨_, p.1.1, p.1.2, y, hy, ?_, ?_, h.symm⟩
  · rw [simplexMap_eq_toTopSimplexMap]
    exact (base_toTopSimplexMap p.1 y).symm.trans (congrArg Prod.fst h')
  · exact congrArg Subtype.val ((height_toTopSimplexMap p.1 y).symm.trans (congrArg Prod.snd h'))

/-- A fibration followed by a homeomorphism is a fibration. -/
theorem isSerreFibration_homeomorph_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : C(X, Y)} (hp : IsSerreFibration p) (e : Y ≃ₜ Z) :
    IsSerreFibration ((e : C(Y, Z)).comp p) := fun n g H hH => by
  obtain ⟨G, hG, hG'⟩ := hp n g ((e.symm : C(Z, Y)).comp H) fun c =>
    (Homeomorph.symm_apply_eq _).2 (hH c)
  refine ⟨G, hG, ?_⟩
  rw [ContinuousMap.comp_assoc, hG']
  exact ContinuousMap.ext fun z => e.apply_symm_apply _

variable (A : Type) [AddCommGroup A] (n : ℕ) {N : ℕ}

/-- The realisation of the map from the families to the cocycles is a fibration. -/
theorem isSerreFibration_differenceMap :
    IsSerreFibration (SSet.toTop.map (differenceMap A n)).hom := by
  refine SSet.isSerreFibration_toTop_map_of_trivial _ fun N c => ?_
  obtain ⟨w, hw⟩ := difference_surjective (A := A) (n := n) (0 : Fin (N + 1)) c
  let W {k : SimplexCategoryᵒᵖ} (τ : (Δ[N] : SSet.{0}).obj k) :
      Fin (k.unop.len + 1) → MultiCocycle A (Fin (k.unop.len + 1)) n := fun v =>
    pull (SSet.stdSimplex.objEquiv τ).toOrderHom (w ((SSet.stdSimplex.objEquiv τ).toOrderHom v))
  have hW {k : SimplexCategoryᵒᵖ} (τ : (Δ[N] : SSet.{0}).obj k) :
      difference (W τ) = (SSet.yonedaEquiv.symm c).app k τ := by
    rw [← hw]
    rfl
  let θ : space A n ⊗ Δ[N] ⟶ families A n :=
    { app k := TypeCat.ofHom fun x => W x.2 + fun _ => x.1 }
  refine ⟨space A n, θ, .of_forall_isPullback_app fun k => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩⟩
  · ext x
    refine (map_add difference (W x.2) fun _ => x.1).trans ?_
    exact (congrArg₂ (· + ·) (hW x.2) ((difference_eq_zero_iff 0).2 ⟨x.1, rfl⟩)).trans (add_zero _)
  · rintro ⟨x, τ⟩ ⟨y, τ'⟩ ⟨h, rfl⟩
    exact Prod.ext (congrFun (add_left_cancel (a := W τ) h) 0) rfl
  · intro (x : Fin (k.unop.len + 1) → MultiCocycle A (Fin (k.unop.len + 1)) n) τ h
    obtain ⟨y, hy⟩ := (difference_eq_zero_iff 0 (w := x - W τ)).1 (by
      rw [map_sub, hW]
      exact sub_eq_zero.2 h)
    exact ⟨(y, τ), (congrArg (W τ + ·) hy).trans (add_sub_cancel _ _), rfl⟩

/-- The linear combination of points of the sphere of the next dimension given by a point of the
realisation of the families. -/
def familyProj : C(SSet.toTop.obj (families A n), LinearSphere A (n + 1)) :=
  (((realization A (n + 1)).trans (LinearSphere.rotation A n)) : C(_, _)).comp
    (SSet.toTop.map (differenceMap A n)).hom

variable {A n}

theorem coeff_familyProj (w : Fin (N + 1) → MultiCocycle A (Fin (N + 1)) n)
    (y : stdSimplex ℝ (Fin (N + 1))) (x : Fin (n + 1) → ℝ) :
    (familyProj A n (SSet.simplexMap (X := families A n) (n := N) w y)).coeff x =
      (w (jump y (x (Fin.last n))).2).1 (fun i => jump y (Fin.init x i)) -
        (w (jump y (x (Fin.last n))).1).1 (fun i => jump y (Fin.init x i)) := by
  refine (LinearSphere.coeff_rotation _ x).trans ?_
  refine (congrArg (LinearSphere.coeff · _) ((congrArg (realization A (n + 1))
    (SSet.toTop_map_simplexMap (differenceMap A n) (n := N) w y)).trans
    (realization_simplexMap (difference w) y))).trans ?_
  exact coeff_point _ _ _

/-- The inclusion of the linear combinations as constant families. -/
def familyIncl : C(LinearSphere A n, SSet.toTop.obj (families A n)) :=
  (SSet.toTop.map (constFamily A n)).hom.comp ((realization A n).symm : C(_, _))

theorem familyIncl_point (c : MultiCocycle A (Fin (N + 1)) n) (y : stdSimplex ℝ (Fin (N + 1))) :
    familyIncl (point c y) = SSet.simplexMap (X := families A n) (n := N) (fun _ => c) y :=
  (congrArg (SSet.toTop.map (constFamily A n)) ((Homeomorph.symm_apply_eq _).2
    (realization_simplexMap (n := n) c y).symm)).trans
    (SSet.toTop_map_simplexMap (constFamily A n) (n := N) c y)

theorem point_zero (y : stdSimplex ℝ (Fin (N + 1))) :
    point (0 : MultiCocycle A (Fin (N + 1)) n) y =
      (OrthogonalSpectrum.reducedLinearization A).base n :=
  LinearSphere.ext fun _ => coeff_point _ _ _

/-- The contraction of the realisation of the families. -/
def familyContract : C(SSet.toTop.obj (families A n) × I, SSet.toTop.obj (families A n)) :=
  (SSet.toTop.map (contraction A n)).hom.comp ((prodInterval (families A n)).symm : C(_, _))

theorem familyContract_zero (e : SSet.toTop.obj (families A n)) :
    familyContract (e, 0) = familyIncl ((OrthogonalSpectrum.reducedLinearization A).base n) := by
  obtain ⟨N, w, y, rfl⟩ := SSet.exists_simplexMap_eq e
  rw [← point_zero y, familyIncl_point]
  refine (congrArg (SSet.toTop.map (contraction A n)) ((Homeomorph.symm_apply_eq _).2
    (Prod.ext (base_ι₀ _).symm (height_ι₀ _).symm :
      _ = prodInterval _ (SSet.toTop.map SSet.ι₀ (SSet.simplexMap w y))))).trans ?_
  rw [SSet.toTop_map_simplexMap, SSet.toTop_map_simplexMap]
  rfl

theorem familyContract_one (e : SSet.toTop.obj (families A n)) : familyContract (e, 1) = e := by
  refine (congrArg (SSet.toTop.map (contraction A n)) ((Homeomorph.symm_apply_eq _).2
    (Prod.ext (base_ι₁ _).symm (height_ι₁ _).symm :
      _ = prodInterval _ (SSet.toTop.map SSet.ι₁ e)))).trans ?_
  have h := congrArg SSet.toTop.map (ι₁_contraction A n)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
  exact ConcreteCategory.congr_hom h e

/-- The contraction of a constant family. -/
theorem exists_familyContract_incl (f : LinearSphere A n) (t : I) :
    ∃ (N : ℕ) (c : MultiCocycle A (Fin (N + 1)) n) (τ : Fin (N + 1) →o Fin 2)
      (y : stdSimplex ℝ (Fin (N + 1))), (∀ j, 0 < y j) ∧ point c y = f ∧
        stdSimplex.map τ y 1 = t ∧ familyContract (familyIncl f, t) =
          SSet.simplexMap (X := families A n) (n := N) (fun v => if τ v = 0 then 0 else c) y := by
  obtain ⟨N, c, τ, y, hy, h, ht, h'⟩ := exists_cylinder_coordinates ((realization A n).symm f) t
  refine ⟨N, c, (SSet.stdSimplex.objEquiv τ).toOrderHom, y, hy, ?_, ht, ?_⟩
  · exact (realization_simplexMap (n := n) c y).symm.trans ((Homeomorph.eq_symm_apply _).1 h)
  · refine (congrArg (SSet.toTop.map (contraction A n))
      ((prodInterval_symm_naturality (constFamily A n) _ t).trans
        ((congrArg (SSet.toTop.map (constFamily A n ▷ Δ[1])) h').trans
          (SSet.toTop_map_simplexMap (X := space A n ⊗ Δ[1]) _ (c, τ) y)))).trans ?_
    exact SSet.toTop_map_simplexMap (contraction A n) _ y

/-- Every element is the linear combination given by an interior point of a simplex. -/
theorem exists_point_eq (f : LinearSphere A n) :
    ∃ (N : ℕ) (c : MultiCocycle A (Fin (N + 1)) n) (y : stdSimplex ℝ (Fin (N + 1))),
      (∀ j, 0 < y j) ∧ point c y = f := by
  obtain ⟨c, y, hy, h⟩ := SSet.exists_cell ((realization A n).symm f)
  exact ⟨_, c.1, y, hy, (realization_simplexMap (n := n) c.1 y).symm.trans
    ((Homeomorph.eq_symm_apply _).1 h)⟩

theorem familyProj_incl (f : LinearSphere A n) :
    familyProj A n (familyIncl f) = (OrthogonalSpectrum.reducedLinearization A).base (n + 1) := by
  obtain ⟨N, c, y, -, rfl⟩ := exists_point_eq f
  rw [familyIncl_point]
  exact LinearSphere.ext fun x => (coeff_familyProj _ _ _).trans (sub_self _)

variable (A n) in
/-- The fibration of the families over the cocycles in one more pair, with its contraction. -/
def coneFibration : ConeFibration (LinearSphere A n) (SSet.toTop.obj (families A n))
    (LinearSphere A (n + 1)) where
  proj := familyProj A n
  incl := familyIncl
  contract := familyContract
  point := (OrthogonalSpectrum.reducedLinearization A).base n
  isSerreFibration := isSerreFibration_homeomorph_comp (isSerreFibration_differenceMap A n) _
  isEmbedding := by
    have (k : SimplexCategoryᵒᵖ) : Mono ((constFamily A n).app k) :=
      (mono_iff_injective _).2 fun _ _ h => congrFun h 0
    have := NatTrans.mono_of_mono_app (constFamily A n)
    exact (SSet.isClosedEmbedding_toTop_map (constFamily A n)).isEmbedding.comp
      (realization A n).symm.isEmbedding
  proj_incl f := (familyProj_incl f).trans (familyProj_incl _).symm
  exists_incl {e} he := by
    obtain ⟨w, y, hy, hw⟩ := SSet.exists_cell e
    generalize SSet.cellDim e = N at w y hy hw
    subst hw
    have h : familyProj A n (SSet.simplexMap w.1 y) =
        LinearSphere.rotation A n (point (difference w.1) y) :=
      congrArg (LinearSphere.rotation A n) ((congrArg (realization A (n + 1))
        (SSet.toTop_map_simplexMap (differenceMap A n) w.1 y)).trans (realization_simplexMap _ y))
    have h' : point (difference w.1) y = point 0 y := (LinearSphere.rotation A n).injective
      (h.symm.trans (he.trans ((familyProj_incl _).trans (((congrArg _ (point_zero y)).trans
        ((OrthogonalSpectrum.reducedLinearization A).act_base _ _)).symm))))
    obtain ⟨c, hc⟩ := (difference_eq_zero_iff 0).1 (point_injective hy h')
    exact ⟨point c y, (familyIncl_point c y).trans (congrArg (SSet.simplexMap · y) hc)⟩
  contract_zero := familyContract_zero
  contract_one := familyContract_one
  contract_point t := by
    obtain ⟨N, c, τ, y, hy, h, -, h'⟩ :=
      exists_familyContract_incl ((OrthogonalSpectrum.reducedLinearization A).base n) t
    obtain rfl : c = 0 := point_injective hy (h.trans (point_zero y).symm)
    simp only [ite_self] at h'
    rw [h', ← familyIncl_point, point_zero]

open FurtherTheory.StableConjugation SymmetricSpectrum in
/-- The contraction moves the elements along their suspensions. -/
theorem suspension_coneFibration (f : LinearSphere A n) (t : I) :
    (coneFibration A n).suspension f t =
      (OrthogonalSpectrum.reducedLinearization A).σ n 1 (n + 1) rfl f (circleCoord.1 t) := by
  obtain ⟨N, c, τ, y, hy, rfl, ht, h⟩ := exists_familyContract_incl f t
  refine LinearSphere.ext fun x => ?_
  refine (congrArg (fun e => (familyProj A n e).coeff x) h).trans
    ((coeff_familyProj _ _ _).trans ?_)
  refine Eq.trans ?_ (LinearSphereRing.value_σ rfl (point c y) _ x).symm
  have hc : LinearSphereRing.value (point c y) (LinearSphereRing.left rfl x : Fin n → ℝ) =
      c.1 fun i => jump y (Fin.init x i) := coeff_point c y (Fin.init x)
  have hr : (LinearSphereRing.right rfl x : Fin 1 → ℝ) = fun _ => x (Fin.last n) :=
    funext fun i => congrArg x (by rw [Subsingleton.elim i 0]; rfl)
  have ht' : upperWeight (stdSimplex.map τ y) 1 = t := (upperWeight_last (N := 1) _).trans ht
  have h2 := le_jump_snd_iff (stdSimplex.map τ y) (x (Fin.last n)) 1
  have h1 := le_jump_fst_iff (stdSimplex.map τ y) (x (Fin.last n)) 1
  rw [jump_map τ.monotone, ht'] at h1 h2
  have e (v : Fin 2) : v = 0 ↔ ¬ 1 ≤ v := by omega
  rw [hc, hr, circleCoord_eq_iff]
  simp only [Prod.map_fst, Prod.map_snd] at h1 h2
  simp only [e, h1, h2]
  rcases lt_trichotomy (t : ℝ) (place (x (Fin.last n))) with ha | ha | ha
  · rw [if_pos ha.not_ge, if_pos ha.not_gt, if_neg fun h => ha.ne (congrArg Subtype.val h)]
    exact sub_self _
  · rw [if_neg (not_not.2 ha.ge), if_pos ha.le.not_gt, if_pos (Subtype.ext ha)]
    exact sub_zero _
  · rw [if_neg (not_not.2 ha.le), if_neg (not_not.2 ha), if_neg fun h => ha.ne'
      (congrArg Subtype.val h)]
    exact sub_self _

end ComplementaryLemmas.MultiCocycle
