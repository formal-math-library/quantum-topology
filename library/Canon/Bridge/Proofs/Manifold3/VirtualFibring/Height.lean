/-
The height of a class on the universal cover, with high cycles bounding high.
-/
import Canon.Bridge.Proofs.Manifold3.VirtualFibring.HalfSpace
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.OfAction
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# Heights on the universal cover of a 3-manifold

An integral class `φ` of a compact 3-manifold has a collared π₁-injective surface whose
complement is labelled by the integers equivariantly.  Interpolated across the collar the labels
give a height on the universal cover that moves by `φ`, and between two consecutive integers this
height has only lifts of collar strips, whose loops are null-homotopic there.  So a one-cycle
above a height bounds, if it bounds at all, above that height less two.

Neither irreducibility nor a compatibility of the labels on the two sides is used.

* `Canon.TwoSidedCut.exists_height`: the height of a labelled π₁-injective collared set.
* `Manifold3.exists_height`: the height of a class of a compact 3-manifold.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.TwoSidedCut

variable {M : Type} [TopologicalSpace M] (C : TwoSidedCut M)

/-- The share of the positive side at a point of the collar of height `t`. -/
def share (t : ℝ) : ℝ :=
  max 0 (min 1 ((t + 1) / 2))

theorem continuous_share : Continuous share := by
  unfold share
  fun_prop

theorem monotone_share : Monotone share := fun a b h => by
  unfold share
  gcongr

/-- The middle of the collar: the points of height in `[-1, 1]`. -/
def middle : Set M :=
  C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1)

theorem isClosed_middle [T2Space M] : IsClosed C.middle := by
  have := isCompact_iff_compactSpace.mp C.isCompact
  exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed

theorem surface_subset_middle : C.surface ⊆ C.middle := fun x hx =>
  ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, by norm_num⟩, C.collar_zero ⟨x, hx⟩⟩

theorem middle_subset_range : C.middle ⊆ range C.collar :=
  image_subset_range _ _

variable {x₀ : M} {act : FundamentalGroup M x₀ → ℤ → ℤ}

/-- The label of the side of `a` at a class in the collar. -/
def sideLabel (L : Labelling act C.surfaceᶜ) {a : ℝ} (ha : a ≠ 0) {x : M} (hx : x ∈ range C.collar)
    (q : Quotient x₀ x) : ℤ :=
  Piece.lift L ((C.endLabelling x₀ ha).toFun x hx q)

open Classical in
/-- The labels, interpolated across the collar. -/
def interpolation (L : Labelling act C.surfaceᶜ) (x : M) (q : Quotient x₀ x) : ℝ :=
  if hx : x ∈ range C.collar then
    (C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hx q : ℝ) + share (C.coord ⟨x, hx⟩).2 *
      ((C.sideLabel L (show (1 : ℝ) ≠ 0 by norm_num) hx q : ℝ) -
        C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hx q)
  else if hS : x ∈ C.surfaceᶜ then (L.toFun x hS q : ℝ) else 0

variable (L : Labelling act C.surfaceᶜ)

theorem interpolation_cast {x y : M} (h : y = x) (q : Quotient x₀ x) :
    C.interpolation L y (q.cast rfl h) = C.interpolation L x q := by
  subst h
  simp

/-- Off the middle the interpolation is the label. -/
theorem interpolation_of_notMem {x : M} (hx : x ∉ C.middle) (q : Quotient x₀ x) :
    C.interpolation L x q = L.toFun x (fun h => hx (C.surface_subset_middle h)) q := by
  have hS : x ∈ C.surfaceᶜ := fun h => hx (C.surface_subset_middle h)
  unfold interpolation
  split_ifs with hr
  · have ht : (C.coord ⟨x, hr⟩).2 ∉ Icc (-1 : ℝ) 1 := fun h =>
      hx ⟨C.coord ⟨x, hr⟩, ⟨mem_univ _, h⟩, C.collar_coord ⟨x, hr⟩⟩
    rcases not_and_or.1 ht with h | h <;> rw [not_le] at h
    · rw [show share (C.coord ⟨x, hr⟩).2 = 0 from
          max_eq_left (min_le_of_right_le (by linarith)), zero_mul, add_zero, sideLabel,
        C.endLabelling_eq_of _ hr hS (by linarith), Piece.lift_of]
    · rw [show share (C.coord ⟨x, hr⟩).2 = 1 by
          rw [share, min_eq_left (by linarith), max_eq_right zero_le_one], one_mul, add_sub_cancel,
        sideLabel, C.endLabelling_eq_of _ hr hS (by linarith), Piece.lift_of]
  · rfl

/-- A loop in front moves the interpolation by the class. -/
theorem interpolation_loop {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hact : ∀ g n, act g n = (φ g).toAdd + n) (g : FundamentalGroup M x₀) (x : M)
    (q : Quotient x₀ x) :
    C.interpolation L x (g.toPath.trans q) = C.interpolation L x q - ((φ g).toAdd : ℝ) := by
  let _ : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ φ
  have hact' : act = fun g n => g • n := funext fun g => funext fun n => hact g n
  subst hact'
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (φ g).toAdd + n := hact
  have hlab : ∀ {a : ℝ} (ha : a ≠ 0) (hr : x ∈ range C.collar),
      C.sideLabel L ha hr (g.toPath.trans q) = C.sideLabel L ha hr q - (φ g).toAdd := by
    intro a ha hr
    rw [sideLabel, sideLabel, (C.endLabelling x₀ ha).map_loop, Piece.lift_smul, hsmul, map_inv,
      toAdd_inv, neg_add_eq_sub]
  unfold interpolation
  split_ifs with hr hS
  · rw [hlab _ hr, hlab _ hr]
    push_cast
    ring
  · rw [L.map_loop]
    show ((g⁻¹ • L.toFun x hS q : ℤ) : ℝ) = _
    rw [hsmul, map_inv, toAdd_inv]
    push_cast
    ring
  · exact absurd (C.surface_subset_range (by simpa using hS)) hr

/-- Along a path in the collar the interpolation follows the height in the collar. -/
theorem interpolation_trans_of_mem {x y : M} (hx : x ∈ range C.collar) (q : Quotient x₀ x)
    (η : Path x y) (hη : ∀ t, η t ∈ range C.collar) :
    C.interpolation L y (q.trans (qmk η)) =
      (C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hx q : ℝ) +
        share (C.coord ⟨y, η.target ▸ hη 1⟩).2 *
          ((C.sideLabel L (show (1 : ℝ) ≠ 0 by norm_num) hx q : ℝ) -
            C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hx q) := by
  have hy : y ∈ range C.collar := η.target ▸ hη 1
  have hlab : ∀ {a : ℝ} (ha : a ≠ 0),
      C.sideLabel L ha hy (q.trans (qmk η)) = C.sideLabel L ha hx q := fun {a} ha => by
    rw [sideLabel, sideLabel, (C.endLabelling x₀ ha).map_path x y hx hy q η hη]
  rw [interpolation, dif_pos hy, hlab, hlab]

/-- Along a path off the middle the interpolation is constant. -/
theorem interpolation_trans_of_notMem {x y : M} (q : Quotient x₀ x) (η : Path x y)
    (hη : ∀ t, η t ∉ C.middle) :
    C.interpolation L y (q.trans (qmk η)) = C.interpolation L x q := by
  rw [C.interpolation_of_notMem L (η.target ▸ hη 1),
    C.interpolation_of_notMem L (η.source ▸ hη 0)]
  exact congrArg _ (L.map_path _ _ _ _ q η fun t h => hη t (C.surface_subset_middle h))

include L in
/-- **The height of a labelled π₁-injective collared set.**  It moves by the class, and a cycle
above a height that bounds, bounds above that height less two. -/
theorem exists_height [T2Space M] [LocallyPathConnectedSpace M] (hinj : IsPi1Injective C.surface)
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hact : ∀ g n, act g n = (φ g).toAdd + n)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} (hp : IsCoveringMap p) {e₀ : E} (he₀ : p e₀ = x₀) :
    ∃ h : C(E, ℝ),
      (∀ (g : FundamentalGroup M x₀) (x : M) (q : Quotient x₀ x),
        h (hp.monodromy (g.toPath.trans q) ⟨e₀, he₀⟩).1 =
          ((φ g).toAdd : ℝ) + h (hp.monodromy q ⟨e₀, he₀⟩).1) ∧
      ∀ (R : ℝ) (z : singularChains E 1), z ∈ chainsWithin {e | R ≤ h e} 1 →
        (∃ w, singularBoundary E 1 w = z) →
        ∃ w ∈ chainsWithin {e | R - 2 < h e} 2, singularBoundary E 1 w = z := by
  let pC : C(E, M) := ⟨p, hp.continuous⟩
  let cls : ∀ e, Quotient x₀ (p e) := fun e =>
    ((qmk (PathConnectedSpace.somePath e₀ e)).map pC).cast he₀.symm rfl
  have hcls : ∀ {e e' : E} (γ : Path e e'),
      cls e' = (cls e).trans (qmk (γ.map hp.continuous)) := by
    intro e e' γ
    have h1 : qmk (PathConnectedSpace.somePath e₀ e') =
        (qmk (PathConnectedSpace.somePath e₀ e)).trans (qmk γ) := Subsingleton.elim _ _
    show ((qmk (PathConnectedSpace.somePath e₀ e')).map pC).cast he₀.symm rfl = _
    rw [h1]
    generalize hP : PathConnectedSpace.somePath e₀ e = P
    subst he₀
    simp only [cls, hP, Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
      Path.Homotopic.Quotient.mk_trans]
    rfl
  let F : E → ℝ := fun e => C.interpolation L (p e) (cls e)
  -- continuity
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun e => ?_
    have hloc : ∀ {V : Set M}, IsOpen V → p e ∈ V → ∀ (f : V → ℝ), Continuous f →
        (∀ e' (γ : Path e e'), (∀ t, p (γ t) ∈ V) → ∀ hv : p e' ∈ V, F e' = f ⟨p e', hv⟩) →
        ContinuousAt F e := by
      intro V hV hVe f hf hFf
      have hU : IsOpen (p ⁻¹' V) := hV.preimage hp.continuous
      have hW : pathComponentIn (p ⁻¹' V) e ∈ 𝓝 e :=
        (hU.pathComponentIn e).mem_nhds (mem_pathComponentIn_self hVe)
      refine (continuousOn_iff_continuous_domRestrict.2 ?_).continuousAt hW
      have hsub : pathComponentIn (p ⁻¹' V) e ⊆ p ⁻¹' V := pathComponentIn_subset
      have heq : (pathComponentIn (p ⁻¹' V) e).domRestrict F =
          fun e' => f ⟨p e'.1, hsub e'.2⟩ := funext fun e' => by
        obtain ⟨γ, hγ⟩ := e'.2
        exact hFf e'.1 γ hγ _
      rw [heq]
      exact hf.comp ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    by_cases hr : p e ∈ range C.collar
    · refine hloc C.isOpenEmbedding.isOpen_range hr (fun y =>
        (C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hr (cls e) : ℝ) + share (C.coord y).2 *
          ((C.sideLabel L (show (1 : ℝ) ≠ 0 by norm_num) hr (cls e) : ℝ) -
            C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) hr (cls e)))
        (continuous_const.add ((continuous_share.comp
          (continuous_snd.comp C.continuous_coord)).mul continuous_const)) fun e' γ hγ hv => ?_
      show C.interpolation L (p e') (cls e') = _
      rw [hcls γ, C.interpolation_trans_of_mem L hr (cls e) _ hγ]
    · refine hloc C.isClosed_middle.isOpen_compl (fun h => hr (C.middle_subset_range h))
        (fun _ => F e) continuous_const fun e' γ hγ hv => ?_
      show C.interpolation L (p e') (cls e') = _
      rw [hcls γ,
        C.interpolation_trans_of_notMem L (cls e) (γ.map hp.continuous) fun t => hγ t]
  refine ⟨⟨fun e => -F e, hF.neg⟩, fun g x q => ?_, fun R z hz hbd => ?_⟩
  · -- the class of the end of a lifted path is the class of the path
    have key : ∀ r : Quotient x₀ x,
        F (hp.monodromy r ⟨e₀, he₀⟩).1 = C.interpolation L x r := by
      intro r
      have h1 := hp.map_liftPathQuotient r ⟨e₀, he₀⟩
      rw [show hp.liftPathQuotient r ⟨e₀, he₀⟩ = qmk (PathConnectedSpace.somePath e₀ _) from
        Subsingleton.elim _ _] at h1
      have hc : cls (hp.monodromy r ⟨e₀, he₀⟩).1 = r.cast rfl (hp.monodromy r ⟨e₀, he₀⟩).2 := by
        show ((qmk (PathConnectedSpace.somePath e₀ _)).map pC).cast he₀.symm rfl = _
        refine (congrArg (fun w : Quotient (p e₀) (p (hp.monodromy r ⟨e₀, he₀⟩).1) =>
          w.cast he₀.symm rfl) h1).trans ?_
        exact Path.Homotopic.Quotient.cast_cast ..
      exact (congrArg (C.interpolation L _) hc).trans (C.interpolation_cast L _ r)
    show -F _ = _ + -F _
    rw [key, key, C.interpolation_loop L hact]
    ring
  · obtain ⟨n, hn₁, hn₂⟩ : ∃ n : ℤ, R - 2 ≤ n ∧ (n : ℝ) < R - 1 :=
      ⟨⌈R - 2⌉, Int.le_ceil _, by linarith [Int.ceil_lt_add_one (R - 2)]⟩
    refine (exists_boundary_eq_above (h := fun e => -F e) hF.neg (a := (n : ℝ) + 1 / 3)
      (b := (n : ℝ) + 2 / 3) (by linarith) ?_ (chainsWithin_mono (fun e he => ?_) hz) hbd).imp
      fun w hw => ⟨chainsWithin_mono (fun e he => ?_) hw.1, hw.2⟩
    swap
    · change R ≤ -F e at he
      show (n : ℝ) + 1 / 3 < -F e
      linarith
    swap
    · change (n : ℝ) + 1 / 3 < -F e at he
      show R - 2 < -F e
      linarith
    -- the band has only strips of the collar
    set B := {e : E // (n : ℝ) + 1 / 3 < -F e ∧ -F e < (n : ℝ) + 2 / 3}
    have hband : ∀ e : B, p e.1 ∈ range C.collar := by
      intro e
      refine C.middle_subset_range (by_contra fun hm => ?_)
      obtain ⟨m, hm'⟩ : ∃ m : ℤ, -F e.1 = m :=
        ⟨-_, by simp only [F, C.interpolation_of_notMem L hm]; push_cast; rfl⟩
      obtain ⟨h1, h2⟩ := e.2
      rw [hm'] at h1 h2
      have h3 : n < m := by exact_mod_cast (show (n : ℝ) < m by linarith)
      have h4 : m < n + 1 := by exact_mod_cast (show (m : ℝ) < n + 1 by linarith)
      omega
    intro x l
    let z₀ := C.coord ⟨p x.1, hband x⟩
    let cl : Path z₀ z₀ :=
      { toFun := fun v => C.coord ⟨p (l v).1, hband (l v)⟩
        continuous_toFun := C.continuous_coord.comp
          ((hp.continuous.comp (continuous_subtype_val.comp l.continuous)).subtype_mk _)
        source' := by simp [z₀]
        target' := by simp [z₀] }
    have hcl : ∀ v, C.collar (cl v) = p (l v).1 := fun v =>
      C.collar_coord ⟨p (l v).1, hband (l v)⟩
    -- the projection of the loop is null in the surface
    have hsigma : qmk (cl.map continuous_fst) = qmk (Path.refl z₀.1) := by
      have hM : qmk (cl.map C.isOpenEmbedding.continuous) = qmk (Path.refl (C.collar z₀)) := by
        have h := (SimplyConnectedSpace.paths_homotopic (l.map continuous_subtype_val)
          (Path.refl x.1)).map pC
        have hc : C.collar z₀ = p x.1 := C.collar_coord _
        rw [show qmk (cl.map C.isOpenEmbedding.continuous) =
            (qmk ((l.map continuous_subtype_val).map hp.continuous)).cast hc hc from
          congrArg qmk (Path.ext (funext hcl)),
          show qmk ((l.map continuous_subtype_val).map hp.continuous) = qmk (Path.refl (p x.1))
            from Path.Homotopic.Quotient.eq.2 h]
        generalize p x.1 = y at hc
        subst hc
        simp
      have hout := C.out_trans_collar (s := z₀.1) (s' := z₀.1) (a := z₀.2) (b := z₀.2) cl
      rw [show qmk (cl.map C.isOpenEmbedding.continuous) = Quotient.refl _ from hM,
        Path.Homotopic.Quotient.trans_refl] at hout
      have h1 : qmk ((cl.map continuous_fst).map continuous_subtype_val) = Quotient.refl _ := by
        have h2 := congrArg (fun r => r.trans (C.out z₀.1 z₀.2).symm) hout
        simpa [Path.Homotopic.Quotient.trans_assoc] using h2.symm
      have h3 := @hinj z₀.1 (FundamentalGroup.fromPath (qmk (cl.map continuous_fst))) 1 (by
        rw [map_one]
        exact congrArg FundamentalGroup.fromPath h1)
      exact congrArg FundamentalGroup.toPath h3
    obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 hsigma
    -- the homotopy in the collar and its lift
    let τ : I × I → ℝ := fun uv => (1 - (uv.1 : ℝ)) * (cl uv.2).2 + (uv.1 : ℝ) * z₀.2
    have hτ : Continuous τ := by fun_prop
    let G : C(I × I, M) := ⟨fun uv => C.collar (K uv, τ uv),
      C.isOpenEmbedding.continuous.comp (K.continuous.prodMk hτ)⟩
    have hG₀ : ∀ v, G (0, v) = p (l v).1 := fun v => by
      have e1 : τ (0, v) = (cl v).2 := by simp [τ]
      show C.collar (K (0, v), τ (0, v)) = _
      rw [e1, K.apply_zero]
      exact hcl v
    let f₀ : C(I, E) := ⟨fun v => (l v).1, continuous_subtype_val.comp l.continuous⟩
    set Φ := hp.liftHomotopy G f₀ hG₀
    have hΦ : ∀ uv, p (Φ uv) = G uv := fun ⟨u, v⟩ => congrFun (hp.liftPath_lifts _ _ _) u
    have hΦ₀ : ∀ v, Φ (0, v) = (l v).1 := fun v => hp.liftPath_zero _ _ _
    have hedge : ∀ v, (∀ u, K (u, v) = z₀.1 ∧ τ (u, v) = z₀.2) → (l v).1 = x.1 →
        ∀ u, Φ (u, v) = x.1 := by
      intro v hv hl u
      have hc : Continuous fun u => Φ (u, v) := Φ.continuous.comp (by fun_prop)
      have := hp.const_of_comp hc (fun a b => by
        show p (Φ (a, v)) = p (Φ (b, v))
        rw [hΦ, hΦ]
        show C.collar (K (a, v), τ (a, v)) = C.collar (K (b, v), τ (b, v))
        rw [(hv a).1, (hv a).2, (hv b).1, (hv b).2]) u 0
      rw [this, hΦ₀, hl]
    have hτend : ∀ u v, cl v = z₀ → τ (u, v) = z₀.2 := fun u v hv => by
      simp only [τ, hv]; ring
    have hs : ∀ u, Φ (u, 0) = x.1 := hedge 0 (fun u =>
      ⟨by simp, hτend u 0 cl.source⟩) (by simp)
    have ht : ∀ u, Φ (u, 1) = x.1 := hedge 1 (fun u =>
      ⟨by simp, hτend u 1 cl.target⟩) (by simp)
    have hend : ∀ v, Φ (1, v) = x.1 := fun v => by
      have hc : Continuous fun v => Φ (1, v) := Φ.continuous.comp (by fun_prop)
      have := hp.const_of_comp hc (fun a b => by
        show p (Φ (1, a)) = p (Φ (1, b))
        rw [hΦ, hΦ]
        show C.collar (K (1, a), τ (1, a)) = C.collar (K (1, b), τ (1, b))
        rw [K.apply_one, K.apply_one]
        simp [τ]) v 0
      rw [this, hs]
    -- the lifted homotopy stays in the band
    have hin : ∀ uv, (n : ℝ) + 1 / 3 < -F (Φ uv) ∧ -F (Φ uv) < (n : ℝ) + 2 / 3 := by
      rintro ⟨u, v⟩
      have hval : ∀ w, F (Φ (w, v)) =
          (C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) (hband x) (cls x.1) : ℝ) +
            share (τ (w, v)) *
              ((C.sideLabel L (show (1 : ℝ) ≠ 0 by norm_num) (hband x) (cls x.1) : ℝ) -
                C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) (hband x) (cls x.1)) := by
        intro w
        let γ : Path x.1 (Φ (w, v)) :=
          { toFun := fun r => Φ (w, v * r)
            continuous_toFun := Φ.continuous.comp (by fun_prop)
            source' := by simp [hs]
            target' := by simp }
        have hγ : ∀ r, γ.map hp.continuous r ∈ range C.collar := fun r => by
          show p (Φ (w, v * r)) ∈ _
          rw [hΦ]
          exact mem_range_self _
        show C.interpolation L _ (cls _) = _
        rw [hcls γ, C.interpolation_trans_of_mem L (hband x) (cls x.1) _ hγ]
        congr 3
        exact (congrArg Prod.snd (C.isOpenEmbedding.injective
          ((C.collar_coord _).trans (hΦ (w, v))))).trans rfl
      have hv := (l v).2
      have hx := x.2
      rw [← hΦ₀ v, hval] at hv
      rw [show x.1 = Φ (1, v) from (hend v).symm, hval] at hx
      rw [hval]
      have hbetween : min (share (τ (0, v))) (share (τ (1, v))) ≤ share (τ (u, v)) ∧
          share (τ (u, v)) ≤ max (share (τ (0, v))) (share (τ (1, v))) := by
        have hmem : min (τ (0, v)) (τ (1, v)) ≤ τ (u, v) ∧
            τ (u, v) ≤ max (τ (0, v)) (τ (1, v)) := by
          simp only [τ, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, one_mul, zero_mul, add_zero,
            sub_self, zero_add]
          rcases le_total (cl v).2 z₀.2 with hle | hle <;>
            simp only [hle, min_eq_left, min_eq_right, max_eq_left, max_eq_right] <;>
            constructor <;> nlinarith [u.2.1, u.2.2]
        rw [← monotone_share.map_min, ← monotone_share.map_max]
        exact ⟨monotone_share hmem.1, monotone_share hmem.2⟩
      rcases le_total (share (τ (0, v))) (share (τ (1, v))) with hle | hle <;>
        simp only [hle, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at hbetween <;>
        rcases le_total (0 : ℝ)
          ((C.sideLabel L (show (1 : ℝ) ≠ 0 by norm_num) (hband x) (cls x.1) : ℝ) -
            C.sideLabel L (show (-1 : ℝ) ≠ 0 by norm_num) (hband x) (cls x.1)) with hd | hd <;>
        constructor <;> nlinarith [hbetween.1, hbetween.2, hv.1, hv.2, hx.1, hx.2]
    exact ⟨{
      toFun := fun uv => ⟨Φ uv, hin uv⟩
      continuous_toFun := Φ.continuous.subtype_mk _
      map_zero_left := fun v => Subtype.ext (hΦ₀ v)
      map_one_left := fun v => Subtype.ext (hend v)
      prop' := fun u v hv => by
        rcases hv with rfl | rfl
        · exact Subtype.ext ((hs u).trans (by simp))
        · exact Subtype.ext ((ht u).trans (by simp)) }⟩

end Canon.TwoSidedCut

namespace Manifold3

open Canon

/-- **Heights of a class on the universal cover.**  A non-trivial integral class of a compact
connected smooth 3-manifold has a height on every simply connected covering that moves by the
class, such that a one-cycle above a height that bounds, bounds above that height less two. -/
theorem exists_height {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    {p : E → M} (hp : IsCoveringMap p) {e₀ : E} (he₀ : p e₀ = x₀) :
    ∃ h : C(E, ℝ),
      (∀ (g : FundamentalGroup M x₀) (x : M) (q : Quotient x₀ x),
        h (hp.monodromy (g.toPath.trans q) ⟨e₀, he₀⟩).1 =
          ((φ g).toAdd : ℝ) + h (hp.monodromy q ⟨e₀, he₀⟩).1) ∧
      ∀ (R : ℝ) (z : singularChains E 1), z ∈ chainsWithin {e | R ≤ h e} 1 →
        (∃ w, singularBoundary E 1 w = z) →
        ∃ w ∈ chainsWithin {e | R - 2 < h e} 2, singularBoundary E 1 w = z := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let act : MulAction (FundamentalGroup M x₀) ℤ := MulAction.compHom ℤ φ
  have hsmul : ∀ (g : FundamentalGroup M x₀) (n : ℤ), g • n = (φ g).toAdd + n := fun _ _ => rfl
  have hadj : TreeSplitting.PreservesAdj (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h => by
      rw [intLine_adj_iff] at h ⊢
      rw [hsmul, hsmul]
      omega
  have hinv : TreeSplitting.NoInversion (FundamentalGroup M x₀) (SimpleGraph.hasse ℤ) :=
    fun g a b h hab hba => by
      rw [intLine_adj_iff] at h
      rw [hsmul] at hab hba
      omega
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hφ (MonoidHom.ext hall)
  obtain ⟨S, hS, -, -, ⟨-, hinj⟩, -⟩ := exists_reduced_surface_of_action isTree_intLine
    hadj hinv (W₀ := ∅)
    { toFun := fun x hx => hx.elim, map_loop := fun x hx => hx.elim,
      map_path := fun x _ hx => hx.elim }
    (Or.inl rfl) fun n => ⟨t, by
      rw [hsmul]
      intro h
      exact ht (toAdd_eq_zero.1 (by omega))⟩
  obtain ⟨C, rfl⟩ := hS.smooth.isTwoSided.exists_twoSidedCut hS.smooth.1.isCompact
  obtain ⟨L⟩ := hS.complement
  exact C.exists_height L hinj hsmul hp he₀

end Manifold3
