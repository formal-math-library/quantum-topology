/-
Étale algebras give local homeomorphisms of complex points.
-/
import Canon.Lemmas.AlgebraicGeometry.HolomorphicExtension.NaturalTopology
import Canon.Lemmas.Analysis.SimpleRoot
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Complex points of étale algebras

Let `S` be an algebra over `R`, both over `ℂ`.  If `S` is étale over `R` at a complex point `x`,
then near `x` the points of `S` are the points of `R`: locally `S` is given by a polynomial over `R`
with a simple root, and a simple root is an analytic function of the coefficients.  Over a
polynomial algebra `A[X]` this gives coordinates on a family of curves.

## Main definitions

* `Algebra.polynomialPointsHomeo`: the points of `A[X]` are the pairs of a number and a point of
  `A`.

## Main results

* `Algebra.isOpenEmbedding_comp_toAlgHom`: the points of a localisation.
* `Algebra.exists_openPartialHomeomorph_of_isEtaleAt`: the points of an étale algebra.
* `Algebra.exists_openPartialHomeomorph_prod`: coordinates on a family of curves.
-/

open Filter Topology Polynomial

noncomputable section

namespace Algebra

attribute [local instance] pointTopology

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
  [IsScalarTower ℂ R S]

/-- The value of an element at a point is continuous in the point. -/
theorem continuous_apply_point (a : R) : Continuous fun χ : R →ₐ[ℂ] ℂ => χ a :=
  (continuous_apply a).comp continuous_induced_dom

/-- The restriction of the points of an algebra is continuous. -/
theorem continuous_comp_toAlgHom : Continuous fun y : S →ₐ[ℂ] ℂ =>
    y.comp (IsScalarTower.toAlgHom ℂ R S) :=
  continuous_induced_rng.2 (continuous_pi fun a => continuous_apply_point (algebraMap R S a))

/-- The points of a localisation are the points at which the element does not vanish. -/
theorem range_comp_toAlgHom (f : R) [IsLocalization.Away f S] :
    Set.range (fun y : S →ₐ[ℂ] ℂ => y.comp (IsScalarTower.toAlgHom ℂ R S)) = {χ | χ f ≠ 0} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun y =>
    ((IsLocalization.Away.algebraMap_isUnit f).map y).ne_zero) fun χ hχ => ?_
  have h : ∀ a : Submonoid.powers f, IsUnit (χ a) := by
    rintro ⟨_, n, rfl⟩
    exact (map_pow χ f n).symm ▸ (IsUnit.mk0 _ hχ).pow n
  exact ⟨IsLocalization.liftAlgHom h, AlgHom.ext fun a => by simp⟩

/-- The points of a localisation are an open part of the points. -/
theorem isOpenEmbedding_comp_toAlgHom (f : R) [IsLocalization.Away f S] :
    IsOpenEmbedding fun y : S →ₐ[ℂ] ℂ => y.comp (IsScalarTower.toAlgHom ℂ R S) := by
  have hf (y : S →ₐ[ℂ] ℂ) : y (algebraMap R S f) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit f).map y).ne_zero
  refine ⟨⟨⟨le_antisymm continuous_comp_toAlgHom.le_induced ?_⟩, fun y y' h => ?_⟩, ?_⟩
  · let _ : TopologicalSpace (S →ₐ[ℂ] ℂ) :=
      .induced (fun y => y.comp (IsScalarTower.toAlgHom ℂ R S)) inferInstance
    have hc (a : R) : Continuous fun y : S →ₐ[ℂ] ℂ => y (algebraMap R S a) :=
      (continuous_apply_point a).comp (f := fun y : S →ₐ[ℂ] ℂ =>
        y.comp (IsScalarTower.toAlgHom ℂ R S)) continuous_induced_dom
    refine Continuous.le_induced (f := fun (y : S →ₐ[ℂ] ℂ) a => y a) (continuous_pi fun s => ?_)
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj f s
    refine ((hc a).div ((hc f).pow n) fun y => pow_ne_zero n (hf y)).congr fun y => ?_
    rw [Pi.div_apply, Pi.pow_apply, div_eq_iff (pow_ne_zero n (hf y)), ← h, map_mul, map_pow]
  · exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers f)
      (RingHom.ext fun a => DFunLike.congr_fun h a))
  · rw [range_comp_toAlgHom f]
    exact isOpen_ne.preimage (continuous_apply_point f)

/-! ### Standard étale algebras -/

/-- The value of a polynomial in an element. -/
theorem apply_aeval (y : S →ₐ[ℂ] ℂ) (x : S) (p : R[X]) :
    y (aeval x p) = (p.map (y.comp (IsScalarTower.toAlgHom ℂ R S)).toRingHom).eval (y x) := by
  rw [eval_map, aeval_def, ← AlgHom.coe_toRingHom, hom_eval₂]
  rfl

/-- The values of a polynomial whose coefficients depend on a point are continuous. -/
theorem continuous_eval_map (p : R[X]) :
    Continuous fun q : (R →ₐ[ℂ] ℂ) × ℂ => (p.map q.1.toRingHom).eval q.2 := by
  simp only [eval_map, eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply_point _).comp continuous_fst).mul (continuous_snd.pow j)

/-- The values of a polynomial are analytic if the coefficients and the argument are. -/
theorem analyticAt_eval_map {κ : ℂ → R →ₐ[ℂ] ℂ} {z : ℂ → ℂ} {t : ℂ}
    (hκ : ∀ a, AnalyticAt ℂ (fun u => κ u a) t) (hz : AnalyticAt ℂ z t) (p : R[X]) :
    AnalyticAt ℂ (fun u => (p.map (κ u).toRingHom).eval (z u)) t := by
  simp only [eval_map, eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun j _ => (hκ _).mul (hz.pow j)

variable (P : StandardEtalePresentation R S)

/-- The points of a standard étale algebra are given by a point of the base and a root. -/
theorem exists_point {χ : R →ₐ[ℂ] ℂ} {z : ℂ} (hf : (P.f.map χ.toRingHom).eval z = 0)
    (hg : (P.g.map χ.toRingHom).eval z ≠ 0) :
    ∃ y : S →ₐ[ℂ] ℂ, y.comp (IsScalarTower.toAlgHom ℂ R S) = χ ∧ y P.x = z := by
  let _ := χ.toRingHom.toAlgebra
  have : IsScalarTower ℂ R ℂ := .of_algebraMap_eq fun c => (χ.commutes c).symm
  have h : P.HasMap z := ⟨(eval_map _ _).symm.trans hf, by
    rw [isUnit_iff_ne_zero, aeval_def, ← eval_map]; exact hg⟩
  refine ⟨((P.lift z h).comp P.equivRing.toAlgHom).restrictScalars ℂ, AlgHom.ext fun a => ?_, ?_⟩
  · exact ((P.lift z h).comp P.equivRing.toAlgHom).commutes a
  · simp

/-- A point of a standard étale algebra is the point of the base with the root below it, also for
the topologies. -/
theorem isEmbedding_prod_x : IsEmbedding fun y : S →ₐ[ℂ] ℂ =>
    (y.comp (IsScalarTower.toAlgHom ℂ R S), y P.x) := by
  have hg (y : S →ₐ[ℂ] ℂ) : y (aeval P.x P.g) ≠ 0 := (P.hasMap.2.map y).ne_zero
  refine ⟨⟨le_antisymm (continuous_comp_toAlgHom.prodMk
    (continuous_apply_point P.x)).le_induced ?_⟩, fun y y' h => AlgHom.ext fun s => ?_⟩
  · let _ : TopologicalSpace (S →ₐ[ℂ] ℂ) :=
      .induced (fun y => (y.comp (IsScalarTower.toAlgHom ℂ R S), y P.x)) inferInstance
    have hc (p : R[X]) : Continuous fun y : S →ₐ[ℂ] ℂ => y (aeval P.x p) := by
      simp only [apply_aeval]
      exact (continuous_eval_map p).comp (f := fun y : S →ₐ[ℂ] ℂ =>
        (y.comp (IsScalarTower.toAlgHom ℂ R S), y P.x)) continuous_induced_dom
    refine Continuous.le_induced (f := fun (y : S →ₐ[ℂ] ℂ) a => y a) (continuous_pi fun s => ?_)
    obtain ⟨p, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
    refine ((hc p).div ((hc P.g).pow n) fun y => pow_ne_zero n (hg y)).congr fun y => ?_
    rw [Pi.div_apply, Pi.pow_apply, div_eq_iff (pow_ne_zero n (hg y)), ← h, map_mul, map_pow]
  · obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
    have hv (q : R[X]) : y (aeval P.x q) = y' (aeval P.x q) := by
      rw [apply_aeval, apply_aeval, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
    refine mul_right_cancel₀ (pow_ne_zero n (hg y)) ?_
    rw [← map_pow, ← map_mul, hp, hv, ← hp, map_mul, map_pow, map_pow, hv]

/-- The root below the points near a point `y` is a function of the point of the base, and it
depends analytically on it. -/
theorem exists_root (y : S →ₐ[ℂ] ℂ) : ∃ r : (R →ₐ[ℂ] ℂ) → ℂ,
    ContinuousAt r (y.comp (IsScalarTower.toAlgHom ℂ R S)) ∧
    r (y.comp (IsScalarTower.toAlgHom ℂ R S)) = y P.x ∧
    (∀ᶠ q in 𝓝 (y.comp (IsScalarTower.toAlgHom ℂ R S), y P.x),
      (P.f.map q.1.toRingHom).eval q.2 = 0 ↔ r q.1 = q.2) ∧
    ∀ (κ : ℂ → R →ₐ[ℂ] ℂ) (t : ℂ), κ t = y.comp (IsScalarTower.toAlgHom ℂ R S) →
      (∀ a, AnalyticAt ℂ (fun u => κ u a) t) → AnalyticAt ℂ (fun u => r (κ u)) t := by
  let n := P.f.natDegree
  let c (χ : R →ₐ[ℂ] ℂ) (j : Fin (n + 1)) : ℂ := χ (P.f.coeff j)
  let F (v : Fin (n + 1) → ℂ) : ℂ[X] := ∑ j : Fin (n + 1), monomial j (v j)
  have hF (χ : R →ₐ[ℂ] ℂ) : F (c χ) = P.f.map χ.toRingHom := by
    rw [(P.f.map χ.toRingHom).as_sum_range' (n + 1) (Nat.lt_succ_of_le natDegree_map_le),
      Finset.sum_range]
    simp [F, c]
  have hc : Continuous c := continuous_pi fun j => continuous_apply_point _
  obtain ⟨g, hg, hg0, hgF⟩ := exists_analyticAt_root (P := F) (n := n)
    (b := c (y.comp (IsScalarTower.toAlgHom ℂ R S))) (w := y P.x)
    (fun j => by
      simp only [F, finsetSum_coeff, coeff_monomial]
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      split_ifs
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _
      · exact analyticAt_const)
    (.of_forall fun v => natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2))
    (by rw [hF, ← apply_aeval, P.hasMap.1, map_zero])
    (by
      rw [hF, derivative_map, ← apply_aeval]
      exact (P.hasMap.isUnit_derivative_f.map y).ne_zero)
  refine ⟨fun χ => g (c χ), hg.continuousAt.comp hc.continuousAt, hg0, ?_, fun κ t ht hκ => ?_⟩
  · refine ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt.eventually hgF |>.mono ?_
    exact fun q hq => hF q.1 ▸ hq
  · exact AnalyticAt.comp (g := g) (ht ▸ hg) (analyticAt_pi_iff.2 fun j => hκ _)

include P in
/-- The map from the points of a standard étale algebra to those of the base is open. -/
theorem isOpenMap_comp_toAlgHom : IsOpenMap fun y : S →ₐ[ℂ] ℂ =>
    y.comp (IsScalarTower.toAlgHom ℂ R S) := by
  refine .of_nhds_le fun y s hs => ?_
  obtain ⟨r, hr, hr0, hrP, -⟩ := exists_root P y
  have ht := tendsto_id.prodMk_nhds (hr0 ▸ hr.tendsto)
  have hg : (P.g.map (y.comp (IsScalarTower.toAlgHom ℂ R S)).toRingHom).eval (y P.x) ≠ 0 := by
    rw [← apply_aeval]
    exact (P.hasMap.2.map y).ne_zero
  obtain ⟨u, hu, hus⟩ := (isEmbedding_prod_x P).isInducing.nhds_eq_comap y ▸ mem_map.1 hs
  filter_upwards [ht.eventually hrP, ht.eventually hu,
    ht.eventually ((continuous_eval_map P.g).continuousAt.eventually_ne hg)] with χ h1 h2 h3
  obtain ⟨y', rfl, hy'⟩ := exists_point P (h1.2 rfl) h3
  refine hus (show (_, y' P.x) ∈ u from ?_)
  rw [hy']
  exact h2

include P in
/-- **Points of a standard étale algebra.** -/
theorem exists_openPartialHomeomorph_of_presentation (x : S →ₐ[ℂ] ℂ) :
    ∃ e : OpenPartialHomeomorph (S →ₐ[ℂ] ℂ) (R →ₐ[ℂ] ℂ), x ∈ e.source ∧
      (∀ y, e y = y.comp (IsScalarTower.toAlgHom ℂ R S)) ∧
      ∀ (κ : ℂ → R →ₐ[ℂ] ℂ) (t : ℂ), κ t ∈ e.target → (∀ a, AnalyticAt ℂ (fun u => κ u a) t) →
        ∀ s, AnalyticAt ℂ (fun u => e.symm (κ u) s) t := by
  obtain ⟨r, -, -, hrP, -⟩ := exists_root P x
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    ((isEmbedding_prod_x P).continuous.continuousAt.eventually hrP)
  have hinj : Set.InjOn (fun y : S →ₐ[ℂ] ℂ => y.comp (IsScalarTower.toAlgHom ℂ R S)) U := by
    intro y hy y' hy' h
    have key (z : S →ₐ[ℂ] ℂ) (hz : z ∈ U) : r (z.comp (IsScalarTower.toAlgHom ℂ R S)) = z P.x :=
      (hU z hz).1 (by rw [← apply_aeval, P.hasMap.1, map_zero])
    exact (isEmbedding_prod_x P).injective (Prod.ext h
      ((key y hy).symm.trans ((congrArg r h).trans (key y' hy'))))
  have : Nonempty (S →ₐ[ℂ] ℂ) := ⟨x⟩
  let e : OpenPartialHomeomorph (S →ₐ[ℂ] ℂ) (R →ₐ[ℂ] ℂ) := .ofContinuousOpen
    (hinj.toPartialEquiv _ U) continuous_comp_toAlgHom.continuousOn (isOpenMap_comp_toAlgHom P) hUo
  refine ⟨e, hxU, fun y => rfl, fun κ t ht hκ s => ?_⟩
  have hκt : ContinuousAt κ t := (IsInducing.induced _).continuousAt_iff.2 <|
    continuousAt_pi.2 fun a => (hκ a).continuousAt
  have hs := (e.continuousAt_symm ht).comp hκt
  have hr (u) (hu : κ u ∈ e.target) : (e.symm (κ u)).comp (IsScalarTower.toAlgHom ℂ R S) = κ u :=
    e.right_inv hu
  have hrt := hκt.eventually (e.open_target.mem_nhds ht)
  obtain ⟨r', -, -, hr', hra⟩ := exists_root P (e.symm (κ t))
  have hx : AnalyticAt ℂ (fun u => e.symm (κ u) P.x) t := by
    refine (hra κ t (hr t ht).symm hκ).congr ?_
    have := ((isEmbedding_prod_x P).continuous.continuousAt.comp hs).eventually hr'
    filter_upwards [this, hrt] with u h1 h2
    refine (congrArg r' (hr u h2)).symm.trans (h1.1 ?_)
    exact (apply_aeval _ _ _).symm.trans (by rw [P.hasMap.1, map_zero])
  have hv (u) (hu : κ u ∈ e.target) (q : R[X]) : e.symm (κ u) (aeval P.x q) =
      (q.map (κ u).toRingHom).eval (e.symm (κ u) P.x) := by rw [apply_aeval, hr u hu]
  have hg (y : S →ₐ[ℂ] ℂ) : y (aeval P.x P.g) ≠ 0 := (P.hasMap.2.map y).ne_zero
  obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  refine ((analyticAt_eval_map hκ hx p).div ((analyticAt_eval_map hκ hx P.g).pow n)
    (pow_ne_zero n ((hv t ht P.g).symm.trans_ne (hg _)))).congr ?_
  filter_upwards [hrt] with u hu
  rw [Pi.div_apply, Pi.pow_apply, ← hv u hu, ← hv u hu, div_eq_iff (pow_ne_zero n (hg _)), ← hp,
    map_mul, map_pow]

/-! ### Étale algebras -/

attribute [local instance] RingHom.ker_isPrime

/-- **Étale algebras give local homeomorphisms.**  Near a point `x` at which `S` is étale over `R`
the points of `S` are the points of `R`, and the values of the elements of `S` depend analytically
on the point of `R`. -/
theorem exists_openPartialHomeomorph_of_isEtaleAt [FinitePresentation R S] (x : S →ₐ[ℂ] ℂ)
    [IsEtaleAt R (RingHom.ker x)] :
    ∃ e : OpenPartialHomeomorph (S →ₐ[ℂ] ℂ) (R →ₐ[ℂ] ℂ), x ∈ e.source ∧
      (∀ y ∈ e.source, e y = y.comp (IsScalarTower.toAlgHom ℂ R S)) ∧
      ∀ (κ : ℂ → R →ₐ[ℂ] ℂ) (t : ℂ), κ t ∈ e.target → (∀ a, AnalyticAt ℂ (fun u => κ u a) t) →
        ∀ s, AnalyticAt ℂ (fun u => e.symm (κ u) s) t := by
  obtain ⟨f, hf, _⟩ := IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker x)
  obtain ⟨x', rfl⟩ := (range_comp_toAlgHom (S := Localization.Away f) f).ge hf
  have : Nonempty (Localization.Away f →ₐ[ℂ] ℂ) := ⟨x'⟩
  let ε := (isOpenEmbedding_comp_toAlgHom (S := Localization.Away f) f).toOpenPartialHomeomorph
  obtain ⟨P⟩ := IsStandardEtale.nonempty_standardEtalePresentation (R := R)
    (S := Localization.Away f)
  obtain ⟨e, hx, he, ha⟩ := exists_openPartialHomeomorph_of_presentation P x'
  refine ⟨ε.symm.trans e, ?_, fun y hy => ?_, fun κ t ht hκ s => ?_⟩
  · refine ⟨ε.map_source (Set.mem_univ x'), ?_⟩
    change ε.symm (ε x') ∈ e.source
    rwa [ε.left_inv (Set.mem_univ x')]
  · refine (he _).trans (AlgHom.ext fun a => ?_)
    refine (congrArg _ (IsScalarTower.algebraMap_apply R S (Localization.Away f) a)).trans ?_
    exact DFunLike.congr_fun (ε.right_inv hy.1) (algebraMap R S a)
  · exact ha κ t ht.1 hκ (algebraMap S _ s)

/-! ### Families of lines -/

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The points of a polynomial algebra are given by the value of the variable and a point of the
algebra of the coefficients. -/
def polynomialPointsHomeo : (A[X] →ₐ[ℂ] ℂ) ≃ₜ ℂ × (A →ₐ[ℂ] ℂ) where
  toFun φ := (φ X, φ.comp (IsScalarTower.toAlgHom ℂ A A[X]))
  invFun q := eval₂AlgHom q.2 q.1 fun _ => .all _ _
  left_inv φ := by ext <;> simp
  right_inv q := Prod.ext (by simp) (AlgHom.ext fun a => by simp)
  continuous_toFun := (continuous_apply_point X).prodMk continuous_comp_toAlgHom
  continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun p => by
    simp only [Function.comp_apply, eval₂AlgHom_apply, eval₂_eq_sum_range]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply_point _).comp continuous_snd).mul (continuous_fst.pow j)

/-- **Coordinates on a family of curves.**  Near a point `x` at which `S` is étale over `A[X]` the
points of `S` are given by the value of the variable and a point of `A`, and the values of the
elements of `S` depend analytically on the first one. -/
theorem exists_openPartialHomeomorph_prod [Algebra A[X] S] [IsScalarTower ℂ A[X] S]
    [FinitePresentation A[X] S] (x : S →ₐ[ℂ] ℂ) [IsEtaleAt A[X] (RingHom.ker x)] :
    ∃ e : OpenPartialHomeomorph (S →ₐ[ℂ] ℂ) (ℂ × (A →ₐ[ℂ] ℂ)), x ∈ e.source ∧
      (∀ y ∈ e.source, (e y).1 = y (algebraMap A[X] S X) ∧
        ∀ a, (e y).2 a = y (algebraMap A[X] S (C a))) ∧
      ∀ q ∈ e.target, ∀ s, AnalyticAt ℂ (fun t => e.symm (t, q.2) s) q.1 := by
  obtain ⟨e, hx, he, ha⟩ := exists_openPartialHomeomorph_of_isEtaleAt (R := A[X]) x
  refine ⟨e.trans polynomialPointsHomeo.toOpenPartialHomeomorph, ⟨hx, trivial⟩, fun y hy => ?_,
    fun q hq s => ?_⟩
  · have h := he y hy.1
    exact ⟨DFunLike.congr_fun h X, fun a => DFunLike.congr_fun h (C a)⟩
  · refine ha (fun t => polynomialPointsHomeo.symm (t, q.2)) q.1 hq.2 (fun p => ?_) s
    change AnalyticAt ℂ (fun t => eval₂AlgHom q.2 t _ p) q.1
    simp only [eval₂AlgHom_apply, eval₂_eq_sum_range]
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_id.pow j)

end Algebra
