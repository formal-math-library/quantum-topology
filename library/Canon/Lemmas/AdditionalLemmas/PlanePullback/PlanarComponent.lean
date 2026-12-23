import Canon.Lemmas.AdditionalLemmas.PlanePullback.Fold
import Canon.Lemmas.AdditionalLemmas.PlanePullback.PlaneComponent

/-!
# Bordisms as planar functions

Every bordism that is a morphism of some dimension is, up to paths, the image of the planar
functions which fall, under a map from the space of planar functions to the cells of the space of
bordisms; and the image of those which rise, under another one.

## Main results

* `AdditionalLemmas.exists_mk_eq_of_isFall`, `AdditionalLemmas.exists_mk_eq_of_isRise`: these maps.
-/

open Set HigherBord HigherCat Bundle AdditionalLemmas.PBordSegal CategoryTheory Simplicial Opposite
open scoped ContDiff

namespace AdditionalLemmas

variable {m N n : ℕ} {p q : Fin N} {β : ℝ → ℝ} {c κ : ℝ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- Intervals that are selected along an automorphism of their indices do not change. -/
theorem reindex_isIso_self {x : SimplexCategory} (φ : x ⟶ x) [IsIso φ] {l : ℕ}
    (I : IntSimplex x.len l) : I.reindex φ.toOrderHom = I := by
  rw [SimplexCategory.eq_id_of_isIso φ]
  rfl

/-- The bordism given by a planar function is a pullback along a map of the plane. -/
theorem isPlaneVertex_planarBord (hp : (p : ℕ) + 1 = m) (hq : (q : ℕ) = m)
    (f : StableStrSimplex F E n N (fun i => ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len) 0)
    (h : IsFold f.1.1 p q β c) (hκ : κ ≠ 0) (P : PlanarSimplex 1 0 0)
    {v : StableStrSimplex F E n N (fun i => ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len) 0}
    (hv : ((planarBord hp hq f h hκ).app (op (⦋1⦌, ⦋0⦌))).app (op ⦋0⦌) P = v) :
    IsPlaneVertex p q (exists_isField f (len_cellIndexFunctor_snd hq)).choose f v (v.1.1 p)
      (v.1.1 q) (fun x y => β (y - P.φ pt x)) (fun _ => c) fun _ _ => (κ, 0) := by
  subst hv
  refine ⟨rfl, rfl, fun j hj hj' => ?_, ?_⟩
  · have h₁ : (j : ℕ) + 1 ≠ m := fun e => hj (by omega)
    have h₂ : (j : ℕ) ≠ m := fun e => hj' (by omega)
    change cellIntervals (fun i => (f.1.1 i).spatial fun _ => 0) (K := (⦋1⦌, ⦋0⦌)) P.I P.J j = _
    rw [cellIntervals, dif_neg h₁, dif_neg h₂]
    have := isIso_cellIndexFunctor_map h₁ h₂ ((SimplexCategory.const ⦋1⦌ ⦋1⦌ 0,
      SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
    exact (reindex_isIso_self _ _).trans (still_zero _)
  · have h₁ : planarMap p q β c P = planeMap p q (fun x y _ => β (y - P.φ pt x)) fun _ _ => c :=
      funext fun t => funext fun s => by rw [Subsingleton.elim s pt]; rfl
    have h₂ : planeForm (l := 0) p q (fun _ _ _ => (κ, 0)) =
        fun _ _ => κ • ContinuousLinearMap.proj p :=
      funext fun t => funext fun s => by simp [planeForm]
    rw [planeGraph, h₂, ← h₁]
    rfl

/-- The inner ends of the intervals in the first of the two directions of a cell. -/
theorem cellIntervals_inner {l : ℕ} {i : Fin N} (h : (i : ℕ) + 1 = m)
    {J : ∀ i, IntSimplex ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) i).len l}
    {K : SimplexCategory × SimplexCategory} {A : IntSimplex K.1.len l} {B : IntSimplex K.2.len l}
    (s : ExtSimplex l) : (cellIntervals J A B i).b 0 s = A.b 0 s ∧
      (cellIntervals J A B i).a (Fin.last _) s = A.a (Fin.last _) s := by
  rw [cellIntervals, dif_pos h]
  let e := SimplexCategory.orderIsoOfIso (asIso ((eqToHom (cellIndexFunctor_fst h)).app K))
  exact ⟨congrArg (A.b · s) e.map_bot, congrArg (A.a · s) e.map_top⟩

/-- The bordism given by a planar function is in the component of the given bordism, if its first
coordinate goes forward from the first interval to the last one. -/
theorem mk_planarBord (hp : (p : ℕ) + 1 = m) (hq : (q : ℕ) = m)
    {f v : ((PBordStr F E n N).obj (op ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}
    (h : IsFold f.1.1 p q β c) (hκ : κ ≠ 0) {P : PlanarSimplex 1 0 0}
    (hv : ((planarBord hp hq f h hκ).app (op (⦋1⦌, ⦋0⦌))).app (op ⦋0⦌) P = v)
    (hβ : ∀ t, deriv β t * κ < 0)
    (h₀ : ∀ z ∈ planarBox P.I P.J pt, z.1 ≤ P.I.b 0 pt →
      β (z.2 - P.φ pt z.1) ≤ (f.1.1 p).b 0 pt)
    (h₁ : ∀ z ∈ planarBox P.I P.J pt, P.I.a 1 pt ≤ z.1 →
      (f.1.1 p).a (Fin.last _) pt ≤ β (z.2 - P.φ pt z.1))
    (hφ : ∀ z ∈ planarBox P.I P.J pt, 0 ≤ κ * deriv (P.φ pt) z.1) :
    SSet.π₀.mk v = SSet.π₀.mk f := by
  have hlen : ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌) p).len = 1 :=
    congrArg SimplexCategory.len (Functor.congr_obj (cellIndexFunctor_fst hp) _)
  have hε := (exists_isField f (len_cellIndexFunctor_snd hq)).choose_spec
  refine IsForward.mk_eq_mk (by omega) hlen (len_cellIndexFunctor_snd hq) hε (κ := κ) ?_
    (h.level pt) (isPlaneVertex_planarBord hp hq f h hκ P hv)
  have hI := cellIntervals_fst (J := fun i => (f.1.1 i).spatial fun _ => 0) (K := (⦋1⦌, ⦋0⦌))
    (A := P.I) (B := P.J) hp pt
  have hI' := cellIntervals_inner (J := fun i => (f.1.1 i).spatial fun _ => 0) (K := (⦋1⦌, ⦋0⦌))
    (A := P.I) (B := P.J) hp pt
  have hJ := cellIntervals_snd (J := fun i => (f.1.1 i).spatial fun _ => 0) (K := (⦋1⦌, ⦋0⦌))
    (A := P.I) (B := P.J) hq pt
  subst hv
  have hbox : ∀ z ∈ planarBox (cellIntervals (fun i => (f.1.1 i).spatial fun _ => 0)
      (K := (⦋1⦌, ⦋0⦌)) P.I P.J p) (cellIntervals (fun i => (f.1.1 i).spatial fun _ => 0)
      (K := (⦋1⦌, ⦋0⦌)) P.I P.J q) pt, z ∈ planarBox P.I P.J pt := fun z hz => by
    rwa [planarBox, hI.1, hI.2.1, hJ.1, hJ.2.1] at hz
  obtain ⟨Φ, hΦ, hΦφ⟩ := P.isSmooth
  have hφ' : Differentiable ℝ (P.φ pt) := by
    rw [← funext (hΦφ pt)]
    exact (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hβ' : ∀ t, HasDerivAt β (deriv β t) t := fun t =>
    (h.smooth.differentiable (by simp) t).hasDerivAt
  have hx : ∀ x y, deriv (fun x => β (y - P.φ pt x)) x =
      deriv β (y - P.φ pt x) * -deriv (P.φ pt) x := fun x y =>
    ((hβ' _).comp x ((hφ' x).hasDerivAt.const_sub y)).deriv
  have hy : ∀ x y, deriv (fun y => β (y - P.φ pt x)) y = deriv β (y - P.φ pt x) := fun x y =>
    ((hβ' _).comp y ((hasDerivAt_id y).sub_const _)).deriv.trans (mul_one _)
  refine ⟨?_, fun z hz => h.box _ pt, fun z hz i hi => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · simp only [← hΦφ]
    exact h.smooth.comp (contDiff_snd.sub (hΦ.comp (contDiff_const.prodMk contDiff_fst)))
  · have hz := hbox z hz
    have hi' : (i : ℕ) < 1 + 1 := i.2.trans_eq (congrArg (· + 1) hlen)
    obtain hi' | hi' : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
    · obtain rfl : i = 0 := Fin.ext hi'
      exact ⟨(h.box _ pt).1.le, h₀ z hz (hi.2.trans_eq hI'.1)⟩
    · obtain rfl : i = Fin.last _ := Fin.ext (hi'.trans hlen.symm)
      exact ⟨h₁ z hz (hI'.2.symm.trans_le hi.1), (h.box _ pt).2.le⟩
  · rw [hx]
    have := mul_nonneg (neg_pos.2 (hβ (z.2 - P.φ pt z.1))).le (hφ z (hbox z hz))
    exact nonneg_of_mul_nonneg_left (b := κ ^ 2) (by linarith) (by positivity)
  · rw [hx]
    rcases P.second_cut pt z (hbox z hz) 0 (hbox z hz).2.1.le (hbox z hz).2.2.le with h' | h' | h'
    · exact .inl (h.cut _ pt (.inl (sub_nonpos.2 h')))
    · exact .inl (h.cut _ pt (.inr (by linarith)))
    · exact .inr (mul_ne_zero (h.deriv_ne_zero _) (neg_ne_zero.2 h'))
  · rw [hy]
    exact hβ _

variable {f : ((PBordStr F E n N).obj (op ((cellIndexFunctor m N).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌}

/-- **Bordisms as falling planar functions**: there is a map from planar functions to the cells of
the space of bordisms that sends every falling function to the component of a given bordism. -/
theorem exists_mk_eq_of_isFall (hm : 0 < m) (hmN : m < N) :
    ∃ Θ : planarCells ⟶ NUpleSimplicialSpace.cells m (PBordStr F E n N),
      ∀ P : PlanarSimplex 1 0 0, P.IsFall →
        SSet.π₀.mk (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) P) = SSet.π₀.mk f := by
  obtain ⟨p, hp⟩ : ∃ p : Fin N, (p : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, Nat.sub_add_cancel hm⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin N, (q : ℕ) = m := ⟨⟨m, hmN⟩, rfl⟩
  obtain ⟨β, c, h, hβ, h₀, h₁⟩ := exists_isFold f.1.1 p q
  refine ⟨planarCellsBord hp hq f h (neg_ne_zero.2 one_ne_zero), fun P hP =>
    mk_planarBord hp hq h (neg_ne_zero.2 one_ne_zero) rfl (fun t => by linarith [hβ t])
      (fun z hz hz' => h₀ _ _ ?_) (fun z hz hz' => h₁ _ _ ?_) fun z hz => ?_⟩
  · exact sub_nonpos.2 (hP.first pt z hz hz')
  · linarith [hP.last pt z hz hz']
  · linarith [hP.deriv_nonpos pt z hz]

/-- **Bordisms as rising planar functions**: there is a map from planar functions to the cells of
the space of bordisms that sends every rising function to the component of a given bordism. -/
theorem exists_mk_eq_of_isRise (hm : 0 < m) (hmN : m < N) :
    ∃ Θ : planarCells ⟶ NUpleSimplicialSpace.cells m (PBordStr F E n N),
      ∀ P : PlanarSimplex 1 0 0, P.IsRise →
        SSet.π₀.mk (((Θ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) P) = SSet.π₀.mk f := by
  obtain ⟨p, hp⟩ : ∃ p : Fin N, (p : ℕ) + 1 = m := ⟨⟨m - 1, by omega⟩, Nat.sub_add_cancel hm⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin N, (q : ℕ) = m := ⟨⟨m, hmN⟩, rfl⟩
  obtain ⟨β, c, h, hβ, h₀, h₁⟩ := exists_isFold f.1.1 p q
  refine ⟨planarCellsBord hp hq f h.flip one_ne_zero, fun P hP =>
    mk_planarBord hp hq h.flip one_ne_zero rfl (fun t => ?_) (fun z hz hz' => h₀ _ _ ?_)
      (fun z hz hz' => h₁ _ _ ?_) fun z hz => ?_⟩
  · rw [deriv_comp_const_sub]
    linarith [hβ (1 - t)]
  · linarith [hP.first pt z hz hz']
  · linarith [hP.last pt z hz hz']
  · linarith [hP.deriv_nonneg pt z hz]

end AdditionalLemmas
