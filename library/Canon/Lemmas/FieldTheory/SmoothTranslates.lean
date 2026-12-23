/-
Products of translates are smooth when single translates are.
-/
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Push
import Canon.Lemmas.FieldTheory.SmoothProducts

/-!
# Products of translates

Let the values of a prefactorization algebra on `ℝⁿ` be convenient and its products bounded, and let
each translation move elements from an open to the translated open.  If the translates of every
single element, extended to a fixed open, depend smoothly on the translation, then so do the
products of several translates, and their partial derivatives are the products in which one factor
is differentiated.

## Main results

* `PrefactorizationAlgebra.prod_extend_family`: products do not change when factors are extended.
* `PrefactorizationAlgebra.HasBoundedProducts.contDiffAt_moving`: products of smooth families of
  elements whose supports move are smooth.
* `PrefactorizationAlgebra.HasBoundedProducts.exists_contDiffOn_translates`: products of translates
  are smooth.
-/

universe v u w

open CategoryTheory TopologicalSpace Set
open scoped ContDiff Topology

noncomputable section

namespace PrefactorizationAlgebra

section Extend

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  (F : PrefactorizationAlgebra.{v} R X)

/-- The extension of a product is the product in the larger open. -/
theorem extend_prod_family {k : ℕ} {U : Fin k → Opens X} {W W' : Opens X} (hU : ∀ i, U i ≤ W)
    (hW : W ≤ W') (hd : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    (F.extend hW).f r (F.prod U hU hd hr a) = F.prod U (fun i => (hU i).trans hW) hd hr a := by
  cases k with
  | zero =>
    simp only [prod]
    rw [← F.extend_trans bot_le hW]
    simp
  | succ k => exact F.extend_mul _ _ _ _ _ _ _

/-- **A product does not change when its factors are extended.** -/
theorem prod_extend_family {k : ℕ} {U U' : Fin k → Opens X} {W : Opens X} (hle : ∀ i, U i ≤ U' i)
    (hU : ∀ i, U' i ≤ W) (hd : Pairwise fun i j => Disjoint (U' i) (U' j)) {p : Fin k → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U' hU hd hr (fun i => (F.extend (hle i)).f (p i) (a i)) =
      F.prod U (fun i => (hle i).trans (hU i)) (fun i j hij => (hd hij).mono (hle i) (hle j)) hr
        a := by
  induction k generalizing W r with
  | zero => rfl
  | succ k ih =>
    have hS : (⨆ i : Fin k, U i.succ) ≤ ⨆ i : Fin k, U' i.succ := iSup_mono fun i => hle i.succ
    exact (congrArg (F.mul _ _ _ _ _) ((ih (fun i => hle i.succ)
      (fun i => le_iSup (fun j => U' j.succ) i)
      (fun _ _ hij => hd fun e => hij (Fin.succ_injective _ e)) rfl fun i => a i.succ).trans
        (F.extend_prod_family (fun i => le_iSup (fun j => U j.succ) i) hS _ _ _).symm)).trans
          (F.mul_extend _ _ _ _ _ _ _ _)

end Extend

section Moving

variable {X : Type w} [TopologicalSpace X] {P : Type*} [NormedAddCommGroup P]
  [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- Opens that move with a parameter and stay disjoint near `x₀` sweep out disjoint opens, also
after a smooth change of the parameter that is the identity near `x₀` and stays close to it. -/
theorem exists_disjoint_swept {k : ℕ} (V : Fin k → P → Opens X) (W : Opens X) {x₀ : Fin k → P}
    (hx₀ : ∀ᶠ x in 𝓝 x₀, (∀ j, V j (x j) ≤ W) ∧
      Pairwise fun i j => Disjoint (V i (x i)) (V j (x j))) :
    ∃ (U : Fin k → Opens X) (σ : Fin k → P → P), (∀ j, U j ≤ W) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧ (∀ j, ContDiff ℝ ∞ (σ j)) ∧
      (∀ j, ∀ᶠ z in 𝓝 (x₀ j), σ j z = z) ∧ (∀ j z, σ j z ∈ interior {z | V j z ≤ U j}) ∧
      ∀ x : Fin k → P, (∀ j, V j (σ j (x j)) ≤ W) ∧
        Pairwise fun i j => Disjoint (V i (σ i (x i))) (V j (σ j (x j))) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hx₀
  have hdom : ∀ x : Fin k → P, (∀ j, dist (x j) (x₀ j) < δ) → (∀ j, V j (x j) ≤ W) ∧
      Pairwise fun i j => Disjoint (V i (x i)) (V j (x j)) := fun x hx =>
    hball ((dist_pi_lt_iff hδ).2 hx)
  obtain ⟨θ, hθ, hθ0, hθδ⟩ := AdditionalLemmas.NormalDiscs.exists_contDiff_eq_self_near_zero P hδ
  have hσδ : ∀ (j : Fin k) (v : P), dist (x₀ j + θ (v - x₀ j)) (x₀ j) < δ := fun j v => by
    simpa [dist_eq_norm] using hθδ _
  have hball' : ∀ j v, dist v (x₀ j) < δ →
      V j v ≤ ⨆ v : {v // dist v (x₀ j) < δ}, V j v := fun j v hv =>
    le_iSup (fun v : {v // dist v (x₀ j) < δ} => V j v) ⟨v, hv⟩
  refine ⟨fun j => ⨆ v : {v // dist v (x₀ j) < δ}, V j v, fun j v => x₀ j + θ (v - x₀ j),
    fun j => iSup_le fun v => ?_, fun i j hij => iSup_disjoint_iff.2 fun v =>
      disjoint_iSup_iff.2 fun w => ?_, fun j => contDiff_const.add
        (hθ.comp (contDiff_id.sub contDiff_const)), fun j => ?_, fun j z => mem_interior.2
          ⟨Metric.ball (x₀ j) δ, fun v hv => hball' j v hv, Metric.isOpen_ball, hσδ j z⟩,
    fun x => hdom _ fun j => hσδ j (x j)⟩
  · have h1 := (hdom (Function.update x₀ j v.1) fun l => ?_).1 j
    · rwa [Function.update_self] at h1
    · obtain rfl | hl := eq_or_ne l j
      · rw [Function.update_self]
        exact v.2
      · rwa [Function.update_of_ne hl, dist_self]
  · have h1 := (hdom (Function.update (Function.update x₀ i v.1) j w.1) fun l => ?_).2 hij
    · simpa [Function.update_of_ne hij] using h1
    · obtain rfl | hl := eq_or_ne l j
      · rw [Function.update_self]
        exact w.2
      · rw [Function.update_of_ne hl]
        obtain rfl | hl := eq_or_ne l i
        · rw [Function.update_self]
          exact v.2
        · rwa [Function.update_of_ne hl, dist_self]
  · have h1 : Filter.Tendsto (fun z => z - x₀ j) (𝓝 (x₀ j)) (𝓝 0) := by
      have h2 : Continuous fun z => z - x₀ j := by fun_prop
      simpa using h2.tendsto (x₀ j)
    filter_upwards [h1.eventually hθ0] with z hz
    simp [hz]

variable {R : Type u} [CommRing R] [Algebra ℝ R] {F : PrefactorizationAlgebra.{v} R X}
  {probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- **Products of smooth families with moving supports are smooth**: let the element `b j x` of the
value of the open `V j x` depend smoothly on `x` after extension to each fixed open.  Then so do
the products, and the derivative in one factor is the product with the derivative of this factor. -/
theorem HasBoundedProducts.contDiffAt_moving (h : F.HasBoundedProducts probe) {k : ℕ}
    (V : Fin k → P → Opens X) (W : Opens X) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    {b : ∀ j x, (F.obj (V j x)).X (p j)}
    (hb : ∀ j (U : Opens X), ∀ χ ∈ probe U (p j), ∃ g : P → ℝ,
      (∀ x (hx : V j x ≤ U), g x = χ ((F.extend hx).f (p j) (b j x))) ∧
        ContDiffOn ℝ ∞ g (interior {x | V j x ≤ U}))
    {φ : (F.obj W).X r → ℝ} (hφ : φ ∈ probe W r) {g : (Fin k → P) → ℝ}
    (hg : ∀ (x : Fin k → P) (h₁ : ∀ j, V j (x j) ≤ W)
      (h₂ : Pairwise fun i j => Disjoint (V i (x i)) (V j (x j))),
        g x = φ (F.prod _ h₁ h₂ hr fun j => b j (x j)))
    {x₀ : Fin k → P} (hx₀ : ∀ᶠ x in 𝓝 x₀, (∀ j, V j (x j) ≤ W) ∧
      Pairwise fun i j => Disjoint (V i (x i)) (V j (x j))) :
    ContDiffAt ℝ ∞ g x₀ ∧ ∀ (j : Fin k) (v : P) (b' : (F.obj (V j (x₀ j))).X (p j)),
      (∀ (U : Opens X) (hU : x₀ j ∈ interior {x | V j x ≤ U}), ∀ χ ∈ probe U (p j), ∀ g : P → ℝ,
        (∀ x (hx : V j x ≤ U), g x = χ ((F.extend hx).f (p j) (b j x))) →
          fderiv ℝ g (x₀ j) v = χ ((F.extend (interior_subset hU)).f (p j) b')) →
      fderiv ℝ g x₀ (Pi.single j v) = φ (F.prod _ hx₀.self_of_nhds.1 hx₀.self_of_nhds.2 hr
        (Function.update (fun l => b l (x₀ l)) j b')) := by
  obtain ⟨U, σ, hU, hd, hσ, hσ0, hσU, hσV⟩ := exists_disjoint_swept V W hx₀
  have hle : ∀ j z, V j (σ j z) ≤ U j := fun j z => interior_subset (hσU j z)
  -- the families over fixed opens
  let u : ∀ j, P → (F.obj (U j)).X (p j) := fun j z =>
    (F.extend (hle j z)).f (p j) (b j (σ j z))
  have hu : ∀ j, ∀ χ ∈ probe (U j) (p j), ContDiff ℝ ∞ fun z => χ (u j z) := fun j χ hχ => by
    obtain ⟨g, hg, hgs⟩ := hb j (U j) χ hχ
    have h1 : (fun z => χ (u j z)) = g ∘ σ j := funext fun z => (hg _ (hle j z)).symm
    rw [h1, ← contDiffOn_univ]
    exact hgs.comp (hσ j).contDiffOn fun z _ => hσU j z
  have hprod : ∀ x : Fin k → P,
      φ (F.prod U hU hd hr fun j => u j (x j)) = g fun j => σ j (x j) := fun x => by
    rw [hg _ (hσV x).1 (hσV x).2]
    exact congrArg φ (F.prod_extend_family (fun j => hle j (x j)) hU hd hr _)
  have hev : ∀ᶠ x in 𝓝 x₀, (fun j => σ j (x j)) = x := by
    have h1 : ∀ᶠ x in 𝓝 x₀, ∀ j, σ j (x j) = x j := Filter.eventually_all.2 fun j =>
      ((continuous_apply j).tendsto x₀).eventually (hσ0 j)
    exact h1.mono fun x hx => funext hx
  have heq : g =ᶠ[𝓝 x₀] fun x => φ (F.prod U hU hd hr fun j => u j (x j)) :=
    hev.mono fun x hx => ((hprod x).trans (congrArg g hx)).symm
  have hs : ContDiff ℝ ∞ fun x : Fin k → P => φ (F.prod U hU hd hr fun j => u j (x j)) :=
    h.contDiff_prod U hU hd hr (u := fun j (x : Fin k → P) => u j (x j))
      (fun j χ hχ => (hu j χ hχ).comp (contDiff_apply ℝ _ j)) hφ
  refine ⟨hs.contDiffAt.congr_of_eventuallyEq heq, fun j v b' hb' => ?_⟩
  have hU0 : ∀ l, x₀ l ∈ interior {z | V l z ≤ U l} := fun l => by
    have h1 := hσU l (x₀ l)
    rwa [(hσ0 l).self_of_nhds] at h1
  have hle' : ∀ l, V l (x₀ l) ≤ U l := fun l => interior_subset (hU0 l)
  have hval : ∀ l, u l (x₀ l) = (F.extend (hle' l)).f (p l) (b l (x₀ l)) := fun l => by
    have key : ∀ z (hz : V l z ≤ U l), z = x₀ l → (F.extend hz).f (p l) (b l z) =
        (F.extend (hle' l)).f (p l) (b l (x₀ l)) := by
      rintro _ hz rfl
      rfl
    exact key _ (hle l _) (hσ0 l).self_of_nhds
  obtain ⟨w, hw⟩ : ∃ w : Fin k → P, w = Pi.single j v := ⟨_, rfl⟩
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
  have hline' : HasDerivAt (fun t : ℝ => x₀ j + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x₀ j)
  have h1 : HasDerivAt (fun t : ℝ => φ (F.prod U hU hd hr fun l => u l ((x₀ + t • w) l)))
      (fderiv ℝ g x₀ w) 0 := by
    have hf := (hs.differentiable (by simp) (x₀ + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hline
    rwa [zero_smul, add_zero, ← heq.fderiv_eq] at hf
  have h2 := h.hasDerivAt_prod U hU hd hr (fun l => u l (x₀ l)) j
    (u := fun t : ℝ => u j (x₀ j + t • v)) (fun χ hχ => (hu j χ hχ).comp (by fun_prop)) (t := 0)
    (u' := (F.extend (hle' j)).f (p j) b') (fun χ hχ => ?_) hφ
  · have hupd : ∀ t : ℝ, Function.update (fun l => u l (x₀ l)) j (u j (x₀ j + t • v)) =
        fun l => u l ((x₀ + t • w) l) := fun t => funext fun l => by
      obtain rfl | hl := eq_or_ne l j
      · simp [hw]
      · simp [hw, Function.update_of_ne hl, Pi.single_eq_of_ne hl]
    simp only [hupd] at h2
    rw [← hw]
    refine (h1.unique h2).trans (congrArg φ (Eq.trans ?_
      (F.prod_extend_family hle' hU hd hr (Function.update (fun l => b l (x₀ l)) j b'))))
    refine congrArg _ (funext fun l => ?_)
    obtain rfl | hl := eq_or_ne l j
    · simp
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, hval]
  · obtain ⟨g', hg', hgs'⟩ := hb j (U j) χ hχ
    have h3 : HasDerivAt (fun t : ℝ => g' (x₀ j + t • v)) (fderiv ℝ g' (x₀ j) v) 0 := by
      have h4 : DifferentiableAt ℝ g' (x₀ j + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact (hgs'.contDiffAt (isOpen_interior.mem_nhds (hU0 j))).differentiableAt (by simp)
      have h5 := h4.hasFDerivAt.comp_hasDerivAt 0 hline'
      rwa [zero_smul, add_zero] at h5
    rw [hb' (U j) (hU0 j) χ hχ g' hg'] at h3
    refine h3.congr_of_eventuallyEq ?_
    have hc : Filter.Tendsto (fun t : ℝ => x₀ j + t • v) (𝓝 0) (𝓝 (x₀ j)) := by
      simpa using hline'.continuousAt.tendsto
    refine (hc.eventually (hσ0 j)).mono fun t ht => ?_
    exact ((hg' _ (hle j _)).symm.trans (congrArg g' ht))

end Moving

section Translates

variable {R : Type u} [CommRing R] [Algebra ℝ R] {n : ℕ}
  {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- **Products of translates are smooth when single translates are.**  The partial derivatives are
the products in which one factor is differentiated, as a smooth action of the translations asks. -/
theorem HasBoundedProducts.exists_contDiffOn_translates (h : F.HasBoundedProducts probe)
    (T : ∀ x (U : Opens (EuclideanSpace ℝ (Fin n))), F.obj U ⟶ F.obj (translateOpens x U))
    (D : Fin n → F.Derivation 0)
    (hT : ∀ (U V : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p),
      ∀ φ ∈ probe V p, ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ x (hx : translateOpens x U ≤ V), g x = φ ((F.extend hx).f p ((T x U).f p a))) ∧
        ContDiffOn ℝ ∞ g (interior {x | translateOpens x U ≤ V}) ∧
        ∀ x (hx : x ∈ interior {x | translateOpens x U ≤ V}) i,
          fderiv ℝ g x (EuclideanSpace.single i 1) = φ ((F.extend (interior_subset hx)).f p
            ((T x U).f p ((D i).app U (add_zero p) a))))
    {k : ℕ} (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    (a : ∀ j, (F.obj (U j)).X (p j)) {φ : (F.obj W).X r → ℝ} (hφ : φ ∈ probe W r) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ x (hx : x ∈ translationDomain U W),
        g x = φ (F.prod _ hx.1 hx.2 hr fun j => (T (x j) (U j)).f (p j) (a j))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) ∧
      ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k) (i : Fin n),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          φ (F.prod _ (interior_subset hx).1 (interior_subset hx).2 hr fun l =>
            (T (x l) (U l)).f (p l)
              (Function.update a j ((D i).app (U j) (add_zero (p j)) (a j)) l)) := by
  classical
  let g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ := fun x =>
    if hx : x ∈ translationDomain U W then
      φ (F.prod _ hx.1 hx.2 hr fun j => (T (x j) (U j)).f (p j) (a j)) else 0
  have hg : ∀ x (hx : x ∈ translationDomain U W),
      g x = φ (F.prod _ hx.1 hx.2 hr fun j => (T (x j) (U j)).f (p j) (a j)) := fun x hx =>
    dif_pos hx
  have key := fun x (hx : x ∈ interior (translationDomain U W)) =>
    h.contDiffAt_moving (fun j x => translateOpens x (U j)) W hr
      (b := fun j x => (T x (U j)).f (p j) (a j))
      (fun j V χ hχ => (hT (U j) V (p j) (a j) χ hχ).imp fun g hg => ⟨hg.1, hg.2.1⟩) hφ
      (fun x h₁ h₂ => hg x ⟨h₁, h₂⟩) (mem_interior_iff_mem_nhds.1 hx)
  refine ⟨g, hg, fun x hx => (key x hx).1.contDiffWithinAt, fun x hx j i => ?_⟩
  refine ((key x hx).2 j _ ((T (x j) (U j)).f (p j) ((D i).app (U j) (add_zero (p j)) (a j)))
    fun V hV χ hχ g' hg' => ?_).trans (congrArg φ (congrArg _ (funext fun l => ?_)))
  · obtain ⟨g'', hg'', -, hd⟩ := hT (U j) V (p j) (a j) χ hχ
    have e : g' =ᶠ[𝓝 (x j)] g'' := Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hV)
      fun z hz => (hg' z hz).trans (hg'' z hz).symm
    rw [e.fderiv_eq, hd _ hV i]
  · obtain rfl | hl := eq_or_ne l j
    · simp
    · simp [Function.update_of_ne hl]

end Translates

end PrefactorizationAlgebra
