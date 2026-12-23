import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.RadialPush
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath

/-!
# Paths in simplices generate the fundamental groupoid of a realisation

Every arrow of the fundamental groupoid of a realisation is a composite of classes of paths inside
simplices and their inverses.  A path stays in a skeleton; there it is cut into pieces that avoid
the copies of one of two interior points of the top simplices, and each piece is pushed radially
into the skeleton below, the two tracks of its ends lying in simplices.

## Main results

* `CobordismGeneral.forall_of_simplexArrows`: a property of arrows closed under composition and
  inverses that holds of the arrows in simplices holds of all arrows.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Topology unitInterval FundamentalGroupoid

namespace CobordismGeneral

variable {X : SSet.{u}} {Q : MorphismProperty (FundamentalGroupoid (SSet.toTop.obj X))}

/-- A property of the classes of paths depends only on the values of the paths. -/
theorem congr_pathArrow {a b a' b' : SSet.toTop.obj X} {γ : Path a b} {γ' : Path a' b'}
    (h : ∀ t, γ t = γ' t) (hq : Q (fromPath (.mk γ))) : Q (fromPath (.mk γ')) := by
  obtain rfl : a = a' := γ.source.symm.trans ((h 0).trans γ'.source)
  obtain rfl : b = b' := γ.target.symm.trans ((h 1).trans γ'.target)
  obtain rfl : γ = γ' := Path.ext (funext h)
  exact hq

variable (hcomp : ∀ {a b c : FundamentalGroupoid (SSet.toTop.obj X)} (g : a ⟶ b) (h : b ⟶ c),
    Q g → Q h → Q (g ≫ h))
  (hinv : ∀ {a b : FundamentalGroupoid (SSet.toTop.obj X)} (g : a ⟶ b), Q g → Q (inv g))
  (hsimp : ∀ (n : SimplexCategory) (x : X.obj (op n)) {z z' : FundamentalGroupoid (Simp n)}
    (g : z ⟶ z'), Q ((FundamentalGroupoid.map (toTopSimplexMap x)).map g))

include hsimp in
/-- The property holds of a path that lies in one simplex. -/
theorem pathArrow_of_simplex {n : SimplexCategory} (x : X.obj (op n)) (ρ : C(I, Simp n))
    {a b : SSet.toTop.obj X} {γ : Path a b} (h : ∀ t, toTopSimplexMap x (ρ t) = γ t) :
    Q (fromPath (.mk γ)) :=
  congr_pathArrow (γ := (Path.mk ρ rfl rfl).map (toTopSimplexMap x).continuous) h
    (hsimp n x (fromPath (.mk (Path.mk ρ rfl rfl))))

include hsimp in
/-- The property holds of a constant path. -/
theorem pathArrow_of_const {a b : SSet.toTop.obj X} {γ : Path a b} (h : ∀ t, γ t = a) :
    Q (fromPath (.mk γ)) :=
  pathArrow_of_simplex hsimp (cellAt a).simplex.1 (ContinuousMap.const I (cellAt a).coord)
    fun t => (toTopSimplexMap_cellAt a).trans (h t).symm

/-- The skeleton of dimension zero is discrete, so a path in it is constant. -/
theorem eq_source_of_mem_skeletonSet_zero {a b : SSet.toTop.obj X} (γ : Path a b)
    (h : ∀ t, γ t ∈ skeletonSet X 0) (t : I) : γ t = a := by
  let u : Simp ⦋0⦌ := stdSimplex.vertex 0
  have hu : IsInterior u := fun (i : Fin 1) => by
    rw [Subsingleton.elim i 0]
    simp [u]
  have hcl : ∀ S ⊆ skeletonSet X 0, IsClosed S := fun S hS => by
    convert isClosed_image_interior hu
      (Set.ofPred fun y : X.nonDegenerate 0 => toTopSimplexMap y.1 u ∈ S)
    ext p
    refine ⟨fun hp => ?_, fun ⟨y, hy, he⟩ => he ▸ hy⟩
    have hd : (cellAt p).dim = 0 := Nat.le_zero.1 (hS hp)
    have hp' := toTopSimplexMap_cellAt p
    generalize cellAt p = c at hd hp'
    obtain ⟨d, y, v, hv⟩ := c
    subst hd
    have he : toTopSimplexMap y.1 u = p := by
      rw [Subsingleton.elim u v]
      exact hp'
    exact ⟨y, by rwa [Set.mem_ofPred_eq, he], he⟩
  have hopen : IsOpen (γ ⁻¹' {γ 0}) := by
    have : γ ⁻¹' {γ 0} = γ ⁻¹' (skeletonSet X 0 \ {γ 0})ᶜ := by
      ext s
      simp [h s]
    rw [this]
    exact (hcl _ Set.sdiff_subset).isOpen_compl.preimage γ.continuous
  have := IsClopen.eq_univ ⟨(hcl {γ 0} (Set.singleton_subset_iff.2 (h 0))).preimage γ.continuous,
    hopen⟩ ⟨0, rfl⟩
  have ht : t ∈ γ ⁻¹' {γ 0} := this.symm ▸ Set.mem_univ t
  exact ht.trans γ.source

variable {d : ℕ}

include hcomp hinv hsimp in
/-- One step down: a path in a skeleton that avoids the centres. -/
theorem pathArrow_of_notMem_centres
    (ih : ∀ {a b : SSet.toTop.obj X} (γ : Path a b), (∀ t, γ t ∈ skeletonSet X d) →
      Q (fromPath (.mk γ)))
    {c : Simp ⦋d + 1⦌} (hc : IsInterior c) {a b : SSet.toTop.obj X} (γ : Path a b)
    (h : ∀ t, γ t ∈ skeletonSet X (d + 1) ∩ (centres X c)ᶜ) : Q (fromPath (.mk γ)) := by
  let F : C(I × I, SSet.toTop.obj X) := ⟨fun q => radialPush hc (γ q.1) q.2,
    (continuous_radialPush hc).comp (((γ.continuous.comp continuous_fst).subtype_mk
      fun q => h q.1).prodMk continuous_snd)⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let bottom : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let right : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  have hzero : ∀ t, radialPush hc (γ t) 0 = γ t := fun t => by
    by_cases hd : (cellAt (γ t)).dim = d + 1
    · obtain ⟨y, u, hu, he⟩ := exists_radialPush_eq hc hd (h t).2
      rw [he 0, radial_zero, hu]
    · exact radialPush_of_ne hc hd 0
  have hside : ∀ (p : SSet.toTop.obj X) {a' b' : SSet.toTop.obj X} (δ : Path a' b'),
      p ∉ centres X c → (∀ t, radialPush hc p t = δ t) → Q (fromPath (.mk δ)) :=
    fun p a' b' δ hp he => by
      by_cases hd : (cellAt p).dim = d + 1
      · obtain ⟨y, u, -, hu⟩ := exists_radialPush_eq hc hd hp
        exact pathArrow_of_simplex hsimp y.1
          ((⟨radial hc, continuous_radial hc⟩ : C(_, _)).comp
            ⟨fun t => (u, t), continuous_const.prodMk continuous_id⟩)
          fun t => (hu t).symm.trans (he t)
      · exact pathArrow_of_const hsimp fun t => (he t).symm.trans ((radialPush_of_ne hc hd t).trans
          ((radialPush_of_ne hc hd 0).symm.trans ((he 0).trans δ.source)))
  have htop : ∀ s, radialPush hc (γ s) 1 ∈ skeletonSet X d := fun s => by
    by_cases hd : (cellAt (γ s)).dim = d + 1
    · obtain ⟨y, u, -, he⟩ := exists_radialPush_eq hc hd (h s).2
      rw [he 1]
      exact Nat.lt_succ_iff.1 (dim_cellAt_lt y.1 (not_isInterior_radial_one hc u))
    · rw [radialPush_of_ne hc hd]
      exact Nat.lt_succ_iff.1 (lt_of_le_of_ne (h s).1 hd)
  have hsq : fromPath (.mk bottom) =
      fromPath (.mk left) ≫ fromPath (.mk top) ≫ inv (fromPath (.mk right)) :=
    Subsingleton.elim (α := Path.Homotopic.Quotient ((0 : I), (0 : I)) (1, 0)) _ _
  refine congr_pathArrow (γ := bottom.map F.continuous) hzero ?_
  have hmap := congrArg (FundamentalGroupoid.map F).map hsq
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv] at hmap
  change Q ((FundamentalGroupoid.map F).map (fromPath (.mk bottom)))
  rw [hmap]
  exact hcomp _ _ (hside (γ 0) (left.map F.continuous) (h 0).2 fun t => rfl)
    (hcomp _ _ (ih (top.map F.continuous) htop)
      (hinv _ (hside (γ 1) (right.map F.continuous) (h 1).2 fun t => rfl)))

/-- A simplex of positive dimension has two distinct interior points. -/
theorem exists_isInterior_pair (d : ℕ) :
    ∃ c c' : Simp ⦋d + 1⦌, IsInterior c ∧ IsInterior c' ∧ c ≠ c' := by
  let s : ℝ := ∑ i : Fin (d + 1 + 1), ((i : ℕ) + 1 : ℝ)
  have hs : 0 < s := Finset.sum_pos (fun i _ => by positivity) Finset.univ_nonempty
  let c' : Simp ⦋d + 1⦌ := ⟨fun i => ((i : ℕ) + 1 : ℝ) / s, fun i => by positivity,
    (Finset.sum_div _ _ _).symm.trans (div_self hs.ne')⟩
  refine ⟨stdSimplex.barycenter, c', fun i => ?_, fun i => div_pos (by positivity) hs,
    fun e => ?_⟩
  · exact inv_pos.2 (by exact_mod_cast Fintype.card_pos)
  · have h : ((0 : Fin (d + 1 + 1)) : ℕ) + (1 : ℝ) = ((1 : Fin (d + 1 + 1)) : ℕ) + (1 : ℝ) := by
      have := ((DFunLike.congr_fun e (0 : Fin (d + 1 + 1))).symm.trans rfl).trans
        (DFunLike.congr_fun e (1 : Fin (d + 1 + 1)))
      exact (div_left_inj' hs.ne').1 this
    simp at h

include hcomp hinv hsimp in
/-- The property holds of every path in a skeleton. -/
theorem pathArrow_of_mem_skeletonSet (d : ℕ) {a b : SSet.toTop.obj X} (γ : Path a b)
    (h : ∀ t, γ t ∈ skeletonSet X d) : Q (fromPath (.mk γ)) := by
  induction d generalizing a b with
  | zero => exact pathArrow_of_const hsimp (eq_source_of_mem_skeletonSet_zero γ h)
  | succ d ih =>
    obtain ⟨c, c', hc, hc', hne⟩ := exists_isInterior_pair d
    let U : Bool → Set I := fun i => γ ⁻¹' (centres X (cond i c c'))ᶜ
    have hU : ∀ i, IsOpen (U i) := fun i => by
      cases i
      · exact (isClosed_centres hc').isOpen_compl.preimage γ.continuous
      · exact (isClosed_centres hc).isOpen_compl.preimage γ.continuous
    have hcov : Set.univ ⊆ ⋃ i, U i := fun t _ => by
      by_contra ht
      simp only [Set.mem_iUnion, not_exists, U, Set.mem_preimage, Set.mem_compl_iff, not_not] at ht
      obtain ⟨y, hy⟩ := ht true
      obtain ⟨y', hy'⟩ := ht false
      have e := (cellAt_interior y hc).symm.trans
        ((congrArg cellAt (hy.trans hy'.symm)).trans (cellAt_interior y' hc'))
      simp only [RealisationCell.mk.injEq, heq_eq_eq, true_and] at e
      exact hne e.2
    obtain ⟨τ, h0, hm, ⟨m, hlast⟩, hτ⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval hU hcov
    have hpiece : ∀ k, Q (fromPath (.mk (γ.subpath (τ k) (τ (k + 1))))) := fun k => by
      obtain ⟨i, hi⟩ := hτ k
      have hmem : ∀ t, γ.subpath (τ k) (τ (k + 1)) t ∈
          skeletonSet X (d + 1) ∩ (centres X (cond i c c'))ᶜ := fun t => by
        obtain ⟨s, hs, hst⟩ : γ.subpath (τ k) (τ (k + 1)) t ∈
            γ '' Set.Icc (τ k) (τ (k + 1)) := by
          rw [← γ.range_subpath_of_le _ _ (hm (Nat.le_succ k))]
          exact ⟨t, rfl⟩
        rw [← hst]
        exact ⟨h s, hi hs⟩
      cases i
      · exact pathArrow_of_notMem_centres hcomp hinv hsimp
          (fun δ hδ => ih δ hδ) hc' _ hmem
      · exact pathArrow_of_notMem_centres hcomp hinv hsimp
          (fun δ hδ => ih δ hδ) hc _ hmem
    have hk : ∀ k, Q (fromPath (.mk (γ.subpath 0 (τ k)))) := fun k => by
      induction k with
      | zero =>
        rw [h0]
        exact pathArrow_of_const hsimp fun t => by simp
      | succ k ihk =>
        have e : fromPath (.mk (γ.subpath 0 (τ (k + 1)))) =
            fromPath (.mk (γ.subpath 0 (τ k))) ≫ fromPath (.mk (γ.subpath (τ k) (τ (k + 1)))) :=
          Quotient.sound ⟨(Path.Homotopy.subpathTransSubpath γ _ _ _).symm⟩
        rw [e]
        exact hcomp _ _ ihk (hpiece k)
    have hall := hk m
    rw [hlast m le_rfl] at hall
    exact congr_pathArrow (fun t => by simp) hall

include hcomp hinv hsimp in
/-- A property of arrows of the fundamental groupoid of a realisation that is closed under
composition and inverses and holds of the arrows inside simplices holds of every arrow. -/
theorem forall_of_simplexArrows {a b : FundamentalGroupoid (SSet.toTop.obj X)} (g : a ⟶ b) :
    Q g := by
  induction g using Quotient.ind with
  | _ γ =>
    obtain ⟨d, hd⟩ := exists_forall_mem_skeletonSet γ.toContinuousMap
    exact pathArrow_of_mem_skeletonSet hcomp hinv hsimp d γ hd

end CobordismGeneral
