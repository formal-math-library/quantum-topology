import Canon.Braid.Homological.PuncturedDisc
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Lemmas.Topology.ClosedBallPairs
import Canon.Lemmas.Topology.LogCover
import Canon.Lemmas.Topology.UnorderedConfiguration
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Configurations of several points in a punctured disc and the lifts of homeomorphisms

Let `P` be a finite set of marked interior points of the closed unit disc.  The unordered
configurations of `n` distinct points of the disc away from `P` carry two functions without
zeros: the product of the differences of the points with the marked points, and the product of
the squared differences of two of the points.  A homeomorphism of the disc that fixes the
boundary and permutes `P` acts on the configurations, and it lifts to the covering space by
logarithms of the two functions, commuting with the covering transformations and fixing any
point above a configuration of boundary points; isotopic homeomorphisms have homotopic lifts.

## Main definitions and results

* `Braid.Config.punctureProd`, `Braid.Config.sepSq`, `Braid.Config.funs`.
* `Braid.Config.mapFun`: the action of `discHomeoGroup P`.
* `Braid.Config.exists_lift`,
  `Braid.Config.exists_homotopy_of_isotopicThrough`.
-/

open Set Metric Function UnorderedConfigurationSpace

namespace Braid

/-- The points of the closed unit disc that are not marked. -/
abbrev UnmarkedPoint (P : Finset (ball (0 : ℂ) 1)) : Type :=
  {z : closedBall (0 : ℂ) 1 // (z : ℂ) ∉ punctures P}

namespace Config

variable (P : Finset (ball (0 : ℂ) 1)) (n : ℕ)

/-- The unordered configurations of `n` distinct unmarked points of the disc. -/
abbrev Space : Type :=
  UnorderedConfigurationSpace (Fin n) (UnmarkedPoint P)

/-- The ordered configurations. -/
abbrev Tuples : Type :=
  TopCat.configurationSpace (Fin n) (UnmarkedPoint P)

variable {P n}

/-- The `i`-th point of a tuple, as a complex number. -/
def point (w : Tuples P n) (i : Fin n) : ℂ :=
  ((w.1 i : UnmarkedPoint P).1 : ℂ)

/-- The points of a tuple depend continuously on it. -/
theorem continuous_point (i : Fin n) : Continuous fun w : Tuples P n => point w i :=
  continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_entry i))

/-- The points of a tuple are distinct. -/
theorem point_injective (w : Tuples P n) : Injective (point w) := fun _ _ h =>
  w.2 (Subtype.ext (Subtype.ext h))

/-- The product of the squares of the differences of the values of a tuple does not depend on
the order. -/
theorem prod_sq_sub_comp (σ : Equiv.Perm (Fin n)) (v : Fin n → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, (v (σ i) - v (σ j)) ^ 2 =
      ∏ i, ∏ j ∈ Finset.Ioi i, (v i - v j) ^ 2 := by
  have h : ∀ u : Fin n → ℂ, ∏ i, ∏ j ∈ Finset.Ioi i, (u i - u j) ^ 2 =
      (Matrix.vandermonde u).det ^ 2 := by
    intro u
    simp only [Matrix.det_vandermonde, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [h fun i => v (σ i), h v,
    show Matrix.vandermonde (fun i => v (σ i)) = (Matrix.vandermonde v).submatrix σ id from rfl,
    Matrix.det_permute, mul_pow]
  rcases Int.units_eq_one_or σ.sign with e | e <;> simp [e]

section Moved

variable (J : closedBall (0 : ℂ) 1 → ℂ)

/-- The image of a marked point. -/
def markedImage (p : ball (0 : ℂ) 1) : ℂ :=
  J ⟨p, ball_subset_closedBall p.2⟩

/-- The product of the differences of the points and the marked points, after all have been
moved by a map of the disc into the plane. -/
noncomputable def movedProd : Space P n → ℂ :=
  descend (fun w => ∏ i, ∏ p ∈ P, (J (w.1 i).1 - markedImage J p)) fun σ w =>
    Equiv.prod_comp σ fun i => ∏ p ∈ P, (J (w.1 i).1 - markedImage J p)

/-- The product of the squared differences of the points, after they have been moved. -/
noncomputable def movedSep : Space P n → ℂ :=
  descend (fun w => ∏ i, ∏ j ∈ Finset.Ioi i, (J (w.1 i).1 - J (w.1 j).1) ^ 2) fun σ w =>
    prod_sq_sub_comp σ fun i => J (w.1 i).1

/-- The moved functions of an injective map do not vanish. -/
theorem movedProd_ne_zero {J : closedBall (0 : ℂ) 1 → ℂ} (hJ : Injective J) (c : Space P n) :
    movedProd J c ≠ 0 := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  show (∏ i, ∏ p ∈ P, (J (w.1 i).1 - markedImage J p)) ≠ 0
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun p hp => ?_
  exact sub_ne_zero.2 fun h => (w.1 i).2 ⟨p, hp, (congrArg Subtype.val (hJ h)).symm⟩

/-- The moved squared differences of an injective map do not vanish. -/
theorem movedSep_ne_zero {J : closedBall (0 : ℂ) 1 → ℂ} (hJ : Injective J) (c : Space P n) :
    movedSep J c ≠ 0 := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  show (∏ i, ∏ j ∈ Finset.Ioi i, (J (w.1 i).1 - J (w.1 j).1) ^ 2) ≠ 0
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  refine pow_ne_zero 2 (sub_ne_zero.2 fun h => (Finset.mem_Ioi.1 hj).ne ?_)
  exact w.2 (Subtype.ext (hJ h))

end Moved

/-- The function `{z_k} ↦ ∏_k ∏_{p ∈ P} (z_k - p)`. -/
noncomputable def punctureProd : Space P n → ℂ :=
  movedProd Subtype.val

/-- The function `{z_k} ↦ ∏_{j < k} (z_j - z_k) ^ 2`. -/
noncomputable def sepSq : Space P n → ℂ :=
  movedSep Subtype.val

/-- The value of the first function at the configuration of a tuple. -/
theorem punctureProd_mk (w : Tuples P n) :
    punctureProd (mk w) = ∏ i, ∏ p ∈ P, (point w i - (p : ℂ)) :=
  rfl

/-- The value of the second function at the configuration of a tuple. -/
theorem sepSq_mk (w : Tuples P n) :
    sepSq (mk w) = ∏ i, ∏ j ∈ Finset.Ioi i, (point w i - point w j) ^ 2 :=
  rfl

/-- The two functions, as a family. -/
noncomputable def funs : Fin 2 → Space P n → ℂ :=
  ![punctureProd, sepSq]

/-- The moved functions of a continuous family of maps are jointly continuous. -/
theorem continuous_moved {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {J : T → closedBall (0 : ℂ) 1 → ℂ}
    (hJ : Continuous fun q : T × closedBall (0 : ℂ) 1 => J q.1 q.2) :
    Continuous (fun q : T × Space P n => movedProd (J q.1) q.2) ∧
      Continuous (fun q : T × Space P n => movedSep (J q.1) q.2) := by
  have hw : ∀ i, Continuous fun q : T × Tuples P n => J q.1 (q.2.1 i).1 := fun i =>
    hJ.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((continuous_entry i).comp continuous_snd)))
  have hp : ∀ p, Continuous fun q : T × Tuples P n => markedImage (J q.1) p := fun p =>
    hJ.comp (continuous_fst.prodMk continuous_const)
  refine ⟨continuous_descend_prod
      (f := fun t (w : Tuples P n) => ∏ i, ∏ p ∈ P, (J t (w.1 i).1 - markedImage (J t) p))
      (fun t σ w => Equiv.prod_comp σ fun i => ∏ p ∈ P, (J t (w.1 i).1 - markedImage (J t) p)) ?_,
    continuous_descend_prod
      (f := fun t (w : Tuples P n) =>
        ∏ i, ∏ j ∈ Finset.Ioi i, (J t (w.1 i).1 - J t (w.1 j).1) ^ 2)
      (fun t σ w => prod_sq_sub_comp σ fun i => J t (w.1 i).1) ?_⟩
  · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun p _ =>
      (hw i).sub (hp p)
  · exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      ((hw i).sub (hw j)).pow 2

/-- The two functions are continuous. -/
theorem continuous_funs (i : Fin 2) : Continuous (funs (P := P) (n := n) i) := by
  have h := continuous_moved (P := P) (n := n) (T := Unit) (J := fun _ => Subtype.val)
    (continuous_subtype_val.comp continuous_snd)
  fin_cases i
  · exact h.1.comp ((continuous_const (y := ())).prodMk continuous_id)
  · exact h.2.comp ((continuous_const (y := ())).prodMk continuous_id)

/-- The two functions have no zeros. -/
theorem funs_ne_zero (i : Fin 2) (c : Space P n) : funs i c ≠ 0 := by
  fin_cases i
  · exact movedProd_ne_zero Subtype.val_injective c
  · exact movedSep_ne_zero Subtype.val_injective c

/-- A member of `discHomeoGroup P`, on the unmarked points. -/
noncomputable def pointMap (h : discHomeoGroup P) (z : UnmarkedPoint P) : UnmarkedPoint P :=
  ⟨h.1 z.1, (h.2.2 z.1).not.2 z.2⟩

/-- It is injective. -/
theorem pointMap_injective (h : discHomeoGroup P) : Injective (pointMap h) := fun _ _ e =>
  Subtype.ext (h.1.injective (congrArg Subtype.val e))

/-- It is continuous. -/
theorem continuous_pointMap (h : discHomeoGroup P) : Continuous (pointMap h) :=
  Continuous.subtype_mk (h.1.continuous.comp continuous_subtype_val) _

/-- The action of a member of `discHomeoGroup P` on configurations. -/
noncomputable def mapFun (h : discHomeoGroup P) : Space P n → Space P n :=
  map (pointMap h) (pointMap_injective h)

/-- The action is continuous. -/
theorem continuous_mapFun (h : discHomeoGroup P) : Continuous (mapFun (n := n) h) :=
  continuous_map (continuous_pointMap h) _

/-- A product of homeomorphisms acts as the composite. -/
theorem mapFun_mul (h g : discHomeoGroup P) (c : Space P n) :
    mapFun (h * g) c = mapFun h (mapFun g c) := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  rfl

/-- The identity acts trivially. -/
theorem mapFun_one (c : Space P n) : mapFun 1 c = c := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  rfl

/-- A configuration of boundary points is fixed by the action. -/
theorem mapFun_of_norm_eq_one (h : discHomeoGroup P) (w : Tuples P n)
    (hw : ∀ i, ‖point w i‖ = 1) : mapFun h (mk w) = mk w :=
  congrArg mk (Subtype.ext (funext fun i => Subtype.ext (h.2.1 _ (hw i))))

/-- The functions moved by a member of the group are the functions at the image. -/
theorem moved_eq_of_mem {J : closedBall (0 : ℂ) 1 → ℂ} (h : discHomeoGroup P)
    (hJ : ∀ z, J z = h.1 z) (c : Space P n) :
    movedProd J c = punctureProd (mapFun h c) ∧ movedSep J c = sepSq (mapFun h c) := by
  obtain ⟨w, rfl⟩ := mk_surjective c
  obtain rfl : J = fun z => (h.1 z : ℂ) := funext hJ
  refine ⟨?_, rfl⟩
  show (∏ i, ∏ p ∈ P, ((h.1 (w.1 i).1 : ℂ) - (h.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ))) =
    ∏ i, ∏ p ∈ P, ((h.1 (w.1 i).1 : ℂ) - (p : ℂ))
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmem : ∀ p ∈ P, ∃ q ∈ P, (h.1 ⟨(p : ℂ), ball_subset_closedBall p.2⟩ : ℂ) = (q : ℂ) :=
    fun p hp => by
      obtain ⟨q, hq, e⟩ := (h.2.2 ⟨(p : ℂ), ball_subset_closedBall p.2⟩).2 ⟨p, hp, rfl⟩
      exact ⟨q, hq, e.symm⟩
  choose g hg hge using hmem
  refine Finset.prod_bij g hg (fun p hp p' hp' e => ?_) (fun q hq => ?_) fun p hp => by
    rw [hge p hp]
  · have e' := (hge p hp).trans ((congrArg Subtype.val e).trans (hge p' hp').symm)
    have h2 := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ))
      (h.1.injective (Subtype.ext e'))
    exact Subtype.ext h2
  · obtain ⟨p, hp, e⟩ := (h.2.2 (h.1.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩)).1
      (by rw [Homeomorph.apply_symm_apply]; exact ⟨q, hq, rfl⟩)
    refine ⟨p, hp, Subtype.ext ?_⟩
    rw [← hge p hp, show (⟨(p : ℂ), ball_subset_closedBall p.2⟩ : closedBall (0 : ℂ) 1) =
      h.1.symm ⟨(q : ℂ), ball_subset_closedBall q.2⟩ from Subtype.ext e,
      Homeomorph.apply_symm_apply]

/-- **Existence of the lift.**  The action of a member of `discHomeoGroup P` is covered by a
continuous self-map of the covering space by logarithms that commutes with the covering
transformations and fixes a given point above a configuration of boundary points. -/
theorem exists_lift (h : discHomeoGroup P) {x₀ : LogCover.Total (funs (P := P) (n := n))}
    (hx₀ : mapFun h (LogCover.proj x₀) = LogCover.proj x₀) :
    ∃ F : LogCover.Total (funs (P := P) (n := n)) → LogCover.Total (funs (P := P) (n := n)),
      Continuous F ∧ (∀ x, LogCover.proj (F x) = mapFun h (LogCover.proj x)) ∧
        (∀ a x, F (LogCover.deck a x) = LogCover.deck a (F x)) ∧ F x₀ = x₀ := by
  obtain ⟨A, hA0, hA1, hAhomeo, -⟩ :=
    Homeomorph.exists_isotopy_of_forall_norm_eq_one h.1 h.2.1
  let J : unitInterval → closedBall (0 : ℂ) 1 → ℂ := fun s z => (A (s, z) : ℂ)
  have hinj : ∀ s, Injective (J s) := fun s z z' e => (hAhomeo s).injective (Subtype.ext e)
  have hc := continuous_moved (P := P) (n := n) (J := J)
    (continuous_subtype_val.comp A.continuous)
  have h0 : J 0 = Subtype.val := funext fun z => congrArg Subtype.val (hA0 z)
  have h1 := fun c => moved_eq_of_mem (n := n) (J := J 1) h
    (fun z => congrArg Subtype.val (hA1 z)) c
  refine LogCover.exists_lift_of_homotopy (continuous_mapFun h) hx₀
    (G := ![fun q => movedProd (J q.1) q.2, fun q => movedSep (J q.1) q.2]) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · exact hc.1
    · exact hc.2
  · intro i q; fin_cases i
    · exact movedProd_ne_zero (hinj q.1) q.2
    · exact movedSep_ne_zero (hinj q.1) q.2
  · intro i c; fin_cases i
    · exact congrArg (fun j => movedProd j c) h0
    · exact congrArg (fun j => movedSep j c) h0
  · intro i c; fin_cases i
    · exact (h1 c).1
    · exact (h1 c).2

/-- **Isotopies lift to homotopies.**  If `h` is joined to the identity by an isotopy through
the group, a homotopy from the identity of the cover ends at a lift of `h` that commutes with
the covering transformations and fixes the given point above boundary points. -/
theorem exists_homotopy_of_isotopicThrough (h : discHomeoGroup P)
    (hiso : Homeomorph.IsotopicThrough (discHomeoGroup P) 1 h.1)
    {x₀ : LogCover.Total (funs (P := P) (n := n))} {w : Tuples P n}
    (hw : ∀ i, ‖point w i‖ = 1) (hx₀ : LogCover.proj x₀ = mk w) :
    ∃ Φ : unitInterval × LogCover.Total (funs (P := P) (n := n)) →
        LogCover.Total (funs (P := P) (n := n)),
      Continuous Φ ∧ (∀ x, Φ (0, x) = x) ∧
        (∀ x, LogCover.proj (Φ (1, x)) = mapFun h (LogCover.proj x)) ∧
        (∀ a x, Φ (1, LogCover.deck a x) = LogCover.deck a (Φ (1, x))) ∧ Φ (1, x₀) = x₀ := by
  obtain ⟨F, hF0, hF1, hFmem⟩ := Homeomorph.isotopicThrough_iff.1 hiso
  choose k hk hkF using hFmem
  let K : unitInterval → discHomeoGroup P := fun s => ⟨k s, hk s⟩
  have hK0 : K 0 = 1 := Subtype.ext (Homeomorph.ext fun z => (hkF 0 z).trans (hF0 z))
  have hK1 : K 1 = h := Subtype.ext (Homeomorph.ext fun z => (hkF 1 z).trans (hF1 z))
  have hG : Continuous fun q : unitInterval × Space P n => mapFun (K q.1) q.2 := by
    refine continuous_descend_prod
      (f := fun s (w : Tuples P n) =>
        mk ⟨pointMap (K s) ∘ w.1, (pointMap_injective _).comp w.2⟩)
      (fun s σ w => (mk_eq_mk_iff.2 ⟨σ, rfl⟩).symm) ?_
    refine continuous_mk.comp (continuous_tuple fun i => Continuous.subtype_mk ?_ _)
    have e : (fun q : unitInterval × Tuples P n => (K q.1).1 (q.2.1 i).1) =
        fun q => F (q.1, (q.2.1 i).1) := funext fun q => hkF q.1 _
    rw [e]
    exact F.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp ((continuous_entry i).comp continuous_snd)))
  obtain ⟨Φ, hΦ, hΦ0, hΦp, hΦd, hΦx⟩ := LogCover.exists_homotopy_lift (x₀ := x₀)
    continuous_funs funs_ne_zero hG (fun c => by rw [hK0, mapFun_one])
    (fun s => by rw [hx₀]; exact mapFun_of_norm_eq_one (K s) w hw)
  exact ⟨Φ, hΦ, hΦ0, fun x => by rw [hΦp, hK1], hΦd 1, hΦx 1⟩

end Config

end Braid
