/-
The spectral sequence of a cube of complexes whose vertices are reduced Khovanov groups.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeEndgame
import Canon.Lemmas.FloerAnalysis.BDC.CubePage
import Mathlib.Data.Fintype.Pi

/-!
# The spectral sequence of the cube of resolutions

Let generators have positions at the states of a diagram `D`, and let a differential on them not
lower positions.  Suppose that the homology of every state is identified with the functions on
the reduced enhanced states of that state, carrying the map of every edge of the cube to that of
Khovanov's cube.  Then the filtration by the number of ones gives a spectral sequence whose first
page is the reduced Khovanov complex of `D`, whose second page is reduced Khovanov homology and
which converges to the homology of the differential (`exists_spectralSequence`), whose dimension is
then at most that of reduced Khovanov homology (`finrank_homology_le`).

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, proof of
Theorem 6.3.
-/

namespace FloerAnalysis.KhovanovPage

open HeegaardFloer KhovanovB Diagram FilteredComplex CubeComplex

variable {D : PD}

/-- The number of ones of a state. -/
def height (D : PD) (s : D.State) : ℤ :=
  (Finset.univ.filter fun c => s c = true).card

/-- More ones, greater height. -/
theorem height_strictMono : StrictMono (height D) := by
  intro s t hst
  obtain ⟨hle, c, hc⟩ := Pi.lt_def.1 hst
  have hsub : (Finset.univ.filter fun c => s c = true) ⊂
      (Finset.univ.filter fun c => t c = true) := by
    refine (Finset.ssubset_iff_of_subset fun a ha => ?_).2 ⟨c, ?_, ?_⟩
    · rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, Bool.eq_true_of_true_le (ha.2 ▸ hle a)⟩
    · simp [(Bool.lt_iff.1 hc).2]
    · simp [(Bool.lt_iff.1 hc).1]
  unfold height
  exact_mod_cast Finset.card_lt_card hsub

/-- Changing one crossing to its 1-smoothing adds one to the height. -/
theorem height_update {s : D.State} {c : D.Crossing} (hc : s c = false) :
    height D (Function.update s c true) = height D s + 1 := by
  have hset : (Finset.univ.filter fun a => Function.update s c true a = true) =
      insert c (Finset.univ.filter fun a => s a = true) := by
    ext a
    rcases eq_or_ne a c with rfl | ha
    · simp
    · simp [ha]
  unfold height
  rw [hset, Finset.card_insert_of_notMem (by simp [hc])]
  push_cast
  ring

/-- States of consecutive heights in order differ at one crossing. -/
theorem exists_eq_update {s t : D.State} (hle : s ≤ t) (ht : height D t = height D s + 1) :
    ∃ c, s c = false ∧ t = Function.update s c true := by
  obtain ⟨c, hc⟩ : ∃ c, s c ≠ t c := by
    by_contra h
    push Not at h
    rw [funext h] at ht
    omega
  have hsc : s c = false ∧ t c = true := by
    have := hle c
    revert hc this
    generalize s c = a
    generalize t c = b
    cases a <;> cases b <;> simp
  refine ⟨c, hsc.1, ?_⟩
  have hle' : Function.update s c true ≤ t := by
    intro a
    rcases eq_or_ne a c with rfl | ha
    · simp [hsc.2]
    · rw [Function.update_of_ne ha]; exact hle a
  refine (hle'.lt_or_eq.resolve_left fun hlt => ?_).symm
  have h1 := height_strictMono hlt
  rw [height_update hsc.1, ht] at h1
  omega

/-- Over the field with two elements the incidence numbers forget the signs of the edges. -/
theorem incidence_eq_sum_edgeIncidence (x y : EnhancedState D) :
    ((incidence D x y : ℤ) : ZMod 2) =
      ∑ c, ((edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : ZMod 2) := by
  rw [incidence, cubeIncidence, Int.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [edgeSign, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two,
    one_pow, one_mul]

/-- An edge with a non-zero incidence number is the edge of its crossing. -/
theorem of_edgeIncidence_ne_zero {c : D.Crossing} {x y : EnhancedState D}
    (h : ((edgeIncidence mulCoeff comulCoeff D c x y : ℤ) : ZMod 2) ≠ 0) :
    x.state c = false ∧ y.state = Function.update x.state c true := by
  by_contra hn
  refine h ?_
  rw [edgeIncidence, if_neg fun hh => hn ⟨hh.1, hh.2.1⟩, Int.cast_zero]

section

variable {X : Type*} {pos : X → D.State} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)

include hmono in
/-- Between states not in order the component vanishes on homology. -/
theorem edgeMap_eq_zero {v w : D.State} (hvw : height D w = height D v + 1) (hd : d ∘ₗ d = 0)
    (hn : ¬ v ≤ w) (a : differentialHomology (part pos d {v})) :
    CubePage.edgeMap hmono height_strictMono hvw hd a = 0 := by
  obtain ⟨u, rfl⟩ := homologyMk_surjective _ a
  rw [CubePage.edgeMap, homologyMap_homologyMk, homologyMk_eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero]
  refine (Finsupp.ext fun z => ?_).symm
  exact apply_eq_zero hmono fun x hx => extend_apply_of_notMem u.1 fun hxv => hn <| by
    have hz : pos z.1 = w := z.2
    rwa [show pos x = v from hxv, hz] at hx

variable {p : D.Edge}
  (Ψ : ∀ s : D.State, differentialHomology (part pos d {s}) ≃ₗ[ZMod 2]
    ({x : ReducedState D p // x.1.state = s} → ZMod 2))
  (hd : d ∘ₗ d = 0)
  (hΨ : ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
    (a : differentialHomology (part pos d {s}))
    (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
    Ψ (Function.update s c true)
        (CubePage.edgeMap hmono height_strictMono (height_update hc) hd a) y =
      ∑ x : {x : ReducedState D p // x.1.state = s},
        Ψ s a x * ((edgeIncidence mulCoeff comulCoeff D c x.1.1 y.1.1 : ℤ) : ZMod 2))

include hΨ in
/-- The maps between the homologies of two states of consecutive heights are the incidence
numbers of the reduced complex. -/
theorem edgeMap_apply {v w : D.State} (hvw : height D w = height D v + 1)
    (a : differentialHomology (part pos d {v})) (y : {y : ReducedState D p // y.1.state = w}) :
    Ψ w (CubePage.edgeMap hmono height_strictMono hvw hd a) y =
      ∑ x : {x : ReducedState D p // x.1.state = v},
        Ψ v a x * ((reducedIncidence D p x.1 y.1 : ℤ) : ZMod 2) := by
  classical
  by_cases hle : v ≤ w
  · obtain ⟨c, hc, rfl⟩ := exists_eq_update hle hvw
    rw [hΨ v c hc a y]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    rw [reducedIncidence, differentialCoeff, incidence_eq_sum_edgeIncidence]
    refine (Finset.sum_eq_single (f := fun c' => ((edgeIncidence mulCoeff comulCoeff D c' x.1.1
      y.1.1 : ℤ) : ZMod 2)) c (fun c' _ hc' => ?_) fun h => absurd (Finset.mem_univ c) h).symm
    by_contra hne
    obtain ⟨h1, h2⟩ := of_edgeIncidence_ne_zero hne
    rw [y.2, x.2] at h2
    rw [x.2] at h1
    have := congrFun h2 c'
    simp [Function.update_of_ne hc', h1] at this
  · rw [edgeMap_eq_zero hmono hvw hd hle, map_zero, Pi.zero_apply]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    rw [reducedIncidence, differentialCoeff, incidence_eq_sum_edgeIncidence]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_)
    by_contra hne
    obtain ⟨h1, h2⟩ := of_edgeIncidence_ne_zero hne
    rw [y.2, x.2] at h2
    rw [x.2] at h1
    refine hle (h2 ▸ fun a => ?_)
    rcases eq_or_ne a c with rfl | ha
    · simp
    · rw [Function.update_of_ne ha]

/-- A chain of one height is given by its values on the states of that height. -/
def collect (q : ℤ) :
    (∀ v : {v : D.State // height D v = q}, {x : ReducedState D p // x.1.state = v.1} → ZMod 2)
      ≃ₗ[ZMod 2] ({x : ReducedState D p // x.1.height = q} → ZMod 2) where
  toFun g x := g ⟨x.1.1.state, x.2⟩ ⟨x.1, rfl⟩
  invFun f v x := f ⟨x.1, (congrArg (height D) x.2).trans v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := by
    funext v x
    obtain ⟨v, hv⟩ := v
    obtain ⟨x, hx : x.1.state = v⟩ := x
    subst hx
    rfl
  right_inv f := rfl

include hmono in
/-- The step of the height is preserved. -/
theorem step_le (q : ℤ) :
    HeightPage.step (height D ∘ pos) q ≤ (HeightPage.step (height D ∘ pos) q).comap d :=
  CubePage.step_le_comap hmono height_strictMono q

/-- The homology of one height is the reduced Khovanov chain group. -/
noncomputable def heightEquiv (q : ℤ) :
    differentialHomology (HeightPage.block (height D ∘ pos) d q q) ≃ₗ[ZMod 2]
      reducedChains (ZMod 2) D p q :=
  (CubePage.vertexEquiv pos d hmono (height D) height_strictMono q).trans
    (((LinearEquiv.piCongrRight fun v : {v : D.State // height D v = q} => Ψ v.1).trans
      (collect q)).trans (coefficientsEquiv (ZMod 2) D p q).symm)

/-- A coefficient of a chain of one height. -/
theorem coeff_heightEquiv (q : ℤ)
    (a : differentialHomology (HeightPage.block (height D ∘ pos) d q q))
    (x : {x : ReducedState D p // x.1.height = q}) :
    coefficients (ZMod 2) D p q (heightEquiv hmono Ψ q a) x =
      Ψ x.1.1.state (CubePage.vertexEquiv pos d hmono (height D) height_strictMono q a
        ⟨x.1.1.state, x.2⟩) ⟨x.1, rfl⟩ :=
  congrFun ((coefficientsEquiv (ZMod 2) D p q).apply_symm_apply
    (collect q fun v => Ψ v.1
      (CubePage.vertexEquiv pos d hmono (height D) height_strictMono q a v))) x

include hΨ in
/-- **The part raising the height by one induces Khovanov's differential.** -/
theorem heightEquiv_succ (q : ℤ)
    (a : differentialHomology (HeightPage.block (height D ∘ pos) d q q)) :
    heightEquiv hmono Ψ (q + 1) (homologyMap (HeightPage.block (height D ∘ pos) d q (q + 1))
        (HeightPage.block_succ_comm hd (step_le hmono) q) a) =
      reducedChainDifferential (ZMod 2) D p q (heightEquiv hmono Ψ q a) := by
  classical
  refine (coefficients_bijective (ZMod 2) D p (q + 1)).1 (funext fun y => ?_)
  rw [coeff_heightEquiv, coefficients_reducedChainDifferential,
    CubePage.vertexEquiv_edge hmono height_strictMono hd, map_sum, Finset.sum_apply]
  simp only [edgeMap_apply hmono Ψ hd hΨ, coeff_heightEquiv]
  rw [← Fintype.sum_sigma']
  refine Fintype.sum_equiv
    { toFun := fun x => ⟨x.2.1, (congrArg (height D) x.2.2).trans x.1.2⟩
      invFun := fun x => ⟨⟨x.1.1.state, x.2⟩, ⟨x.1, rfl⟩⟩
      left_inv := fun x => by
        obtain ⟨⟨v, hv⟩, x, hx⟩ := x
        change x.1.state = v at hx
        subst hx
        rfl
      right_inv := fun _ => rfl } _ _ fun x => ?_
  obtain ⟨⟨v, hv⟩, x, hx⟩ := x
  change x.1.state = v at hx
  subst hx
  rfl

end

section

variable {X : Type} [Finite X] {pos : X → D.State} {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y) {p : D.Edge}
  (Ψ : ∀ s : D.State, differentialHomology (part pos d {s}) ≃ₗ[ZMod 2]
    ({x : ReducedState D p // x.1.state = s} → ZMod 2))
  (hd : d ∘ₗ d = 0)
  (hΨ : ∀ (s : D.State) (c : D.Crossing) (hc : s c = false)
    (a : differentialHomology (part pos d {s}))
    (y : {y : ReducedState D p // y.1.state = Function.update s c true}),
    Ψ (Function.update s c true)
        (CubePage.edgeMap hmono height_strictMono (height_update hc) hd a) y =
      ∑ x : {x : ReducedState D p // x.1.state = s},
        Ψ s a x * ((edgeIncidence mulCoeff comulCoeff D c x.1.1 y.1.1 : ℤ) : ZMod 2))
include hmono hd hΨ

/-- **The spectral sequence of the cube of resolutions.**  The filtration by the number of ones
is bounded and preserved; its first page with `d₁` is the reduced Khovanov complex, its second
page is reduced Khovanov homology and it converges. -/
theorem exists_spectralSequence (o : D.Orientation) :
    ∃ F : ℤ → Submodule (ZMod 2) (X →₀ ZMod 2),
      (∀ q, F (q + 1) ≤ F q) ∧ (∀ q, F q ≤ (F q).comap d) ∧ (∃ a b, F a = ⊤ ∧ F b = ⊥) ∧
      (∃ e : ∀ q, page d d F F F 1 q ≃ₗ[ZMod 2] reducedChains (ZMod 2) D p q,
        ∀ q, (e (q + 1)).toLinearMap ∘ₗ pageDifferential d d d F F F F hd hd 1 q =
          reducedChainDifferential (ZMod 2) D p q ∘ₗ (e q).toLinearMap) ∧
      (∀ q, Nonempty (page d d F F F 2 q ≃ₗ[ZMod 2]
        DirectSum ℤ fun j => reducedHomology (ZMod 2) D o p
          (q - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j)) ∧
      FilteredComplex.Converges d d F F F :=
  ⟨_, CubeEndgame.spectralSequence hd (step_le hmono) (heightEquiv hmono Ψ)
    (heightEquiv_succ hmono Ψ hd hΨ) o⟩

/-- The homology of the cube is at most as large as reduced Khovanov homology. -/
theorem finrank_homology_le (o : D.Orientation) :
    Module.finrank (ZMod 2) (differentialHomology d) ≤ Module.finrank (ZMod 2)
      (DirectSum (ℤ × ℤ) fun ij => reducedHomology (ZMod 2) D o p ij.1 ij.2) :=
  CubeEndgame.finrank_homology_le hd (step_le hmono) (heightEquiv hmono Ψ)
    (heightEquiv_succ hmono Ψ hd hΨ) o

end

end FloerAnalysis.KhovanovPage
