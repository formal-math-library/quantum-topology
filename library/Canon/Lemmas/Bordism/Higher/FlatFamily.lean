import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.EquationFamily
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Flat bordisms

Let smooth maps, which may depend on parameters, give `d` times and a position in `ℝ^r` to the
points of `ℝ^n`.  The points of an open set whose times lie in the box spanned by intervals form a
bordism of dimension `n`, when they are bounded and closed over the box, can be read from their
times and positions, and have independent times at the cuts.  The coordinates of `ℝ^n` are its
framing.

## Main definitions

* `HigherBord.IsTimeMap I τ D`: the conditions on the times `τ` of the points of `D`.
* `HigherBord.IsPositionMap I τ D p g`: the conditions on their positions.
* `HigherBord.PBordSimplex.flat`, `HigherBord.StrSimplex.flat`: the bordism, without and with its
  framing.

## Main results

* `HigherBord.IsTimeMap.isPositionMap`: the points can serve as their own positions.
* `HigherBord.StrSimplex.graphInf_flat`: the graph of the framing.
-/

open scoped ContDiff Topology

open Module

noncomputable section

namespace HigherBord

/-- A linear map becomes injective when a suitable image of a map is added that is injective on its
kernel. -/
theorem exists_injective_add_comp {V W T : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup T] [Module ℝ T] (A : V →ₗ[ℝ] W) (B : V →ₗ[ℝ] T)
    (h : ∀ v, A v = 0 → B v = 0 → v = 0) (hd : finrank ℝ V ≤ finrank ℝ W) :
    ∃ L : T →ₗ[ℝ] W, Function.Injective (A + L ∘ₗ B) := by
  obtain ⟨C, hC⟩ := (LinearMap.range A).exists_isCompl
  have h₁ : finrank ℝ (LinearMap.ker A) ≤ finrank ℝ C := by
    have h₂ := Submodule.finrank_add_eq_of_isCompl hC
    have h₃ := A.finrank_range_add_finrank_ker
    omega
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.1 h₁
  obtain ⟨ρ, hρ⟩ := (B.domRestrict (LinearMap.ker A)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => Subtype.ext (h v.1 v.2 hv))
  refine ⟨C.subtype ∘ₗ j ∘ₗ ρ, LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun v hv => ?_)⟩
  have h₄ : A v = -(j (ρ (B v))).1 := eq_neg_of_add_eq_zero_left hv
  have h₅ : A v = 0 := Submodule.disjoint_def.1 hC.disjoint _ ⟨v, rfl⟩
    (h₄ ▸ C.neg_mem (j (ρ (B v))).2)
  have h₆ : ρ (B v) = ⟨v, h₅⟩ := LinearMap.congr_fun hρ ⟨v, h₅⟩
  rw [h₆, h₅, eq_comm, neg_eq_zero] at h₄
  exact congrArg Subtype.val (hj ((Subtype.ext h₄).trans j.map_zero.symm))

variable {n r d l : ℕ} {k : Fin d → ℕ} {I : ∀ i : Fin d, IntSimplex (k i) l}
  {τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ} {D : Set ((Fin n → ℝ) × ExtSimplex l)}
  {p : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ} {g : Ambient r d l → Fin n → ℝ}

/-- The times and the parameter of a point of `ℝ^n` with a parameter. -/
def flatTime (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ)
    (q : (Fin n → ℝ) × ExtSimplex l) : (Fin d → ℝ) × ExtSimplex l :=
  (τ (q.1, q.2.1), q.2)

/-- The points of the set `D` with times in the box spanned by intervals. -/
def timeDomain (I : ∀ i : Fin d, IntSimplex (k i) l)
    (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (D : Set ((Fin n → ℝ) × ExtSimplex l)) :
    Set ((Fin n → ℝ) × ExtSimplex l) :=
  {q ∈ D | flatTime τ q ∈ boxFamily I}

/-- The map `τ` gives times to the points of the open set `D` in `ℝ^n`, for every parameter: it is
smooth, the points with times in the box spanned by the intervals are bounded and closed over the
box, and at a point with its time `i` in an interval of this direction the times from the `i`-th on
are independent. -/
structure IsTimeMap (I : ∀ i : Fin d, IntSimplex (k i) l)
    (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (D : Set ((Fin n → ℝ) × ExtSimplex l)) :
    Prop where
  /-- The times are smooth. -/
  smooth : ContDiff ℝ ∞ τ
  /-- The set of points is open. -/
  isOpen : IsOpen D
  /-- The points are closed over the box. -/
  isClosed : ∀ q ∈ closure D, flatTime τ q ∈ boxFamily I → q ∈ D
  /-- The points over the box are bounded. -/
  bounded : Bornology.IsBounded (Prod.fst '' timeDomain I τ D)
  /-- The times are independent at the cuts. -/
  cut : ∀ i j, ∀ q ∈ timeDomain I τ D, (I i).a j q.2 ≤ τ (q.1, q.2.1) i →
    τ (q.1, q.2.1) i ≤ (I i).b j q.2 →
      ∀ w : Fin d → ℝ, ∃ v : Fin n → ℝ, ∀ j', i ≤ j' → fderiv ℝ τ (q.1, q.2.1) (v, 0) j' = w j'

/-- The map `p` gives positions in `ℝ^r` to the points of the set `D` with times in the box: it is
smooth and bounded there, and the smooth map `g` reads the points from their positions and times. -/
structure IsPositionMap (I : ∀ i : Fin d, IntSimplex (k i) l)
    (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (D : Set ((Fin n → ℝ) × ExtSimplex l))
    (p : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) (g : Ambient r d l → Fin n → ℝ) :
    Prop where
  /-- There is room for the points. -/
  le : n ≤ r
  /-- The positions are smooth. -/
  smooth : ContDiff ℝ ∞ p
  /-- The positions are bounded. -/
  bounded : Bornology.IsBounded ((fun q => p (q.1, q.2.1)) '' timeDomain I τ D)
  /-- The reading is smooth. -/
  smooth_read : ContDiff ℝ ∞ g
  /-- The points are read from positions and times. -/
  read : ∀ q ∈ timeDomain I τ D, g (p (q.1, q.2.1), τ (q.1, q.2.1), q.2.1) = q.1

namespace IsTimeMap

/-- The derivative of the equation between the points and their times. -/
theorem fderiv_equation (h : ContDiff ℝ ∞ τ) (e v : Ambient n d l) :
    fderiv ℝ (fun e : Ambient n d l => e.2.1 - τ (e.1, e.2.2)) e v =
      v.2.1 - fderiv ℝ τ (e.1, e.2.2) (v.1, v.2.2) := by
  let a : Ambient n d l →L[ℝ] Fin d → ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let b : Ambient n d l →L[ℝ] (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have h₁ : HasFDerivAt (fun e => τ (b e)) _ e :=
    ((h.differentiable (by simp)) (b e)).hasFDerivAt.comp e b.hasFDerivAt
  have h₂ : HasFDerivAt (fun e : Ambient n d l => e.2.1 - τ (e.1, e.2.2)) _ e :=
    a.hasFDerivAt.sub h₁
  rw [h₂.fderiv]
  rfl

variable (h : IsTimeMap I τ D)

include h

/-- The points with times in the box form an open set. -/
theorem isOpen_timeDomain : IsOpen (timeDomain I τ D) :=
  h.isOpen.inter ((isOpen_boxes I).preimage ((h.smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd))

end IsTimeMap

/-- The points can serve as their own positions. -/
theorem IsTimeMap.isPositionMap (h : IsTimeMap I τ D) : IsPositionMap I τ D Prod.fst Prod.fst :=
  ⟨le_rfl, contDiff_fst, h.bounded, contDiff_fst, fun _ _ => rfl⟩

/-- Part of the points with times in a box have times in a box. -/
theorem timeDomain_mono {D' : Set ((Fin n → ℝ) × ExtSimplex l)} (h : D' ⊆ D) :
    timeDomain I τ D' ⊆ timeDomain I τ D :=
  fun _ hq => ⟨h hq.1, hq.2⟩

/-- An open and closed part of the points has times. -/
theorem IsTimeMap.mono (h : IsTimeMap I τ D) {D' : Set ((Fin n → ℝ) × ExtSimplex l)}
    (hD : D' ⊆ D) (ho : IsOpen D') (hc : closure D' ∩ D ⊆ D') : IsTimeMap I τ D' :=
  ⟨h.smooth, ho, fun q hq hbox => hc ⟨hq, h.isClosed q (closure_mono hD hq) hbox⟩,
    h.bounded.subset (Set.image_mono (timeDomain_mono hD)),
    fun i j q hq => h.cut i j q (timeDomain_mono hD hq)⟩

/-- Part of the points has positions. -/
theorem IsPositionMap.mono (h : IsPositionMap I τ D p g) {k' : Fin d → ℕ}
    {I' : ∀ i : Fin d, IntSimplex (k' i) l} {D' : Set ((Fin n → ℝ) × ExtSimplex l)}
    (hD : timeDomain I' τ D' ⊆ timeDomain I τ D) : IsPositionMap I' τ D' p g :=
  ⟨h.le, h.smooth, h.bounded.subset (Set.image_mono hD), h.smooth_read,
    fun q hq => h.read q (hD hq)⟩

/-- The set of the positions of the points with times in the box, with these times. -/
def flatSet (I : ∀ i : Fin d, IntSimplex (k i) l)
    (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ) (D : Set ((Fin n → ℝ) × ExtSimplex l))
    (p : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) : Set (Total r d l) :=
  (fun q => (p (q.1, q.2.1), flatTime τ q)) '' timeDomain I τ D

/-- The points of `ℝ^n` as their own positions. -/
theorem mem_flatSet_fst {x : Total n d l} : x ∈ flatSet I τ D Prod.fst ↔
    (x.1, x.2.2) ∈ D ∧ x.2 ∈ boxFamily I ∧ x.2.1 = τ (x.1, x.2.2.1) := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, hq.2, rfl⟩
  · rintro ⟨hD, hbox, hx⟩
    have hτ : x.2 = flatTime τ (x.1, x.2.2) := Prod.ext hx rfl
    exact ⟨_, ⟨hD, hτ ▸ hbox⟩, Prod.ext rfl hτ.symm⟩

namespace IsTimeMap

variable (h : IsTimeMap I τ D)

include h

/-- Over the box the points with their times are given by equations. -/
theorem hasEquationOver {x : Total n d l} (hx : x ∈ flatSet I τ D Prod.fst) :
    HasEquationOver (PBordSimplex.box I) (0 : (Fin n → ℝ) →L[ℝ] Fin 0 → ℝ)
      (flatSet I τ D Prod.fst) (fun e => e.2.1 - τ (e.1, e.2.2)) x := by
  obtain ⟨hD, hbox, hτ⟩ := mem_flatSet_fst.1 hx
  have htop : ∀ u : (Fin 0 → ℝ) × (Fin d → ℝ),
      u ∈ verticalSpace (PBordSimplex.box I).M ((0 : (Fin n → ℝ) →L[ℝ] Fin 0 → ℝ) x.1, x.2) :=
    fun u => (verticalSpace_box I ((0 : Fin 0 → ℝ), x.2) hbox).ge Submodule.mem_top
  refine ⟨.of_forall fun e => (contDiff_snd.fst.sub
    (h.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd))).contDiffAt, ?_,
    fun w => ⟨(0, w), htop _, ?_⟩, fun i j h₁ h₂ w => ?_⟩
  · filter_upwards [(continuous_fst.prodMk continuous_snd.snd).continuousAt.eventually
      (h.isOpen.mem_nhds hD)] with z hz
    rw [mem_flatSet_fst, sub_eq_zero]
    exact and_iff_right hz
  · rw [fderiv_equation h.smooth]
    exact (congrArg (w - ·) (map_zero _)).trans (sub_zero w)
  · obtain ⟨v, hv⟩ := h.cut i j (x.1, x.2.2)
      ⟨hD, (show x.2 = flatTime τ (x.1, x.2.2) from Prod.ext hτ rfl) ▸ hbox⟩
      (hτ ▸ h₁) (hτ ▸ h₂) (-w)
    refine ⟨(v, w + fderiv ℝ τ (x.1, x.2.2.1) (v, 0)), htop _, fun j' hj => ?_, ?_⟩
    · simp [hv j' hj]
    · rw [fderiv_equation h.smooth]
      exact add_sub_cancel_right _ _

/-- The bordism of the points of the set `D` with times in the box. -/
def toPBordSimplex : PBordSimplex n n d k l :=
  PBordSimplex.ofEquations (PBordSimplex.box I) (π := (0 : (Fin n → ℝ) →L[ℝ] Fin 0 → ℝ))
    (fun y => ⟨0, Subsingleton.elim _ _⟩) (by omega) (flatSet I τ D Prod.fst)
    (h.bounded.subset (by
      rintro u ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩))
    (fun x hx hbox => by
      have hτ : x.2.1 = τ (x.1, x.2.2.1) :=
        closure_minimal (t := {x : Total n d l | x.2.1 = τ (x.1, x.2.2.1)})
          (fun y hy => (mem_flatSet_fst.1 hy).2.2) (isClosed_eq continuous_snd.fst
            (h.smooth.continuous.comp
              (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd.snd)))) hx
      exact mem_flatSet_fst.2 ⟨h.isClosed _ (map_mem_closure
        (f := fun x : Total n d l => (x.1, x.2.2)) (continuous_fst.prodMk continuous_snd.snd) hx
          fun y hy => (mem_flatSet_fst.1 hy).1)
        ((show x.2 = flatTime τ (x.1, x.2.2) from Prod.ext hτ rfl) ▸ hbox), hbox, hτ⟩)
    fun x hx => ⟨_, h.hasEquationOver hx⟩

/-- A vector is tangent to the bordism when its times are given by the derivative. -/
theorem mem_verticalSpace_iff {x : Total n d l} (hx : x ∈ flatSet I τ D Prod.fst)
    (u : (Fin n → ℝ) × (Fin d → ℝ)) : u ∈ verticalSpace (flatSet I τ D Prod.fst) x ↔
      u.2 = fderiv ℝ τ (x.1, x.2.2.1) (u.1, 0) := by
  rw [(h.hasEquationOver hx).mem_verticalSpace_iff (fun y => ⟨0, Subsingleton.elim _ _⟩)
    (n' := n) (by omega) hx, fderiv_equation h.smooth]
  exact (and_iff_right ((verticalSpace_box I ((0 : Fin 0 → ℝ), x.2)
    (mem_flatSet_fst.1 hx).2.1).ge Submodule.mem_top)).trans sub_eq_zero

end IsTimeMap

/-- The positions are those of the points moved. -/
theorem image_flatSet : (fun x : Total n d l => ((p (x.1, x.2.2.1), x.2) : Total r d l)) ''
    flatSet I τ D Prod.fst = flatSet I τ D p :=
  Set.image_image _ _ _

namespace IsPositionMap

/-- The derivative of a smooth map at a point in the direction of `ℝ^n`. -/
theorem hasFDerivAt_inl {m : ℕ} {f : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin m → ℝ}
    (hf : ContDiff ℝ ∞ f) (u : Fin n → ℝ) (s : Fin (l + 1) → ℝ) :
    HasFDerivAt (fun u => f (u, s)) ((fderiv ℝ f (u, s)).comp (ContinuousLinearMap.inl ℝ _ _)) u :=
  ((hf.differentiable (by simp)) (u, s)).hasFDerivAt.comp u (hasFDerivAt_prodMk_left u s)

variable (h : IsTimeMap I τ D) (hp : IsPositionMap I τ D p g)

include h hp

/-- The derivative of the reading takes the derivatives of the position and the times in a direction
to this direction. -/
theorem fderiv_read {q : (Fin n → ℝ) × ExtSimplex l} (hq : q ∈ timeDomain I τ D) (v : Fin n → ℝ) :
    fderiv ℝ g (p (q.1, q.2.1), τ (q.1, q.2.1), q.2.1)
      (fderiv ℝ p (q.1, q.2.1) (v, 0), fderiv ℝ τ (q.1, q.2.1) (v, 0), 0) = v := by
  have h₁ : HasFDerivAt (fun u => g (p (u, q.2.1), τ (u, q.2.1), q.2.1)) _ q.1 :=
    ((hp.smooth_read.differentiable (by simp)) _).hasFDerivAt.comp q.1
      ((hasFDerivAt_inl hp.smooth q.1 q.2.1).prodMk
        ((hasFDerivAt_inl h.smooth q.1 q.2.1).prodMk (hasFDerivAt_const q.2.1 q.1)))
  have h₂ : (fun u => g (p (u, q.2.1), τ (u, q.2.1), q.2.1)) =ᶠ[𝓝 q.1] id := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (h.isOpen_timeDomain.mem_nhds hq)] with u hu
    exact hp.read _ hu
  exact congrArg (· v) (h₁.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq h₂))

/-- Near a point the position is given by a smooth function of the point and its times that is
injective in the directions of `ℝ^n`. -/
theorem exists_move {x : Total n d l} (hx : x ∈ flatSet I τ D Prod.fst) :
    ∃ G : Ambient n d l → Fin r → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      (∀ y ∈ flatSet I τ D Prod.fst, p (y.1, y.2.2.1) = G y.toAmbient) ∧
      ∀ v, fderiv ℝ G x.toAmbient (v, fderiv ℝ τ (x.1, x.2.2.1) (v, 0), 0) =
        fderiv ℝ p (x.1, x.2.2.1) (v, 0) := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨L, hL⟩ := exists_injective_add_comp
    ((fderiv ℝ p (q.1, q.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap
    ((fderiv ℝ τ (q.1, q.2.1)).comp (ContinuousLinearMap.inl ℝ _ _)).toLinearMap
    (fun v h₁ h₂ => by
      rw [← hp.fderiv_read h hq v]
      change fderiv ℝ p (q.1, q.2.1) (v, 0) = 0 at h₁
      change fderiv ℝ τ (q.1, q.2.1) (v, 0) = 0 at h₂
      rw [h₁, h₂]
      exact map_zero _)
    (by simpa using hp.le)
  let G : Ambient n d l → Fin r → ℝ := fun e =>
    p (e.1, e.2.2) - L.toContinuousLinearMap (e.2.1 - τ (e.1, e.2.2))
  have hG : ∀ e v, fderiv ℝ G e v = fderiv ℝ p (e.1, e.2.2) (v.1, v.2.2) -
      L (v.2.1 - fderiv ℝ τ (e.1, e.2.2) (v.1, v.2.2)) := fun e v => by
    let b : Ambient n d l →L[ℝ] (Fin n → ℝ) × (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
    have h₁ : HasFDerivAt (fun e => p (b e)) _ e :=
      ((hp.smooth.differentiable (by simp)) (b e)).hasFDerivAt.comp e b.hasFDerivAt
    have h₂ : DifferentiableAt ℝ (fun e : Ambient n d l => e.2.1 - τ (e.1, e.2.2)) e :=
      (contDiff_snd.fst.sub
        (h.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd))).differentiable (by simp) e
    have h₃ : HasFDerivAt G _ e :=
      h₁.sub (L.toContinuousLinearMap.hasFDerivAt.comp e h₂.hasFDerivAt)
    rw [h₃.fderiv, ← IsTimeMap.fderiv_equation h.smooth]
    rfl
  refine ⟨G, (hp.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)).sub
    (L.toContinuousLinearMap.contDiff.comp (contDiff_snd.fst.sub
      (h.smooth.comp (contDiff_fst.prodMk contDiff_snd.snd)))), fun u hu => ?_, fun y hy => ?_,
    fun v => ?_⟩
  · rw [hG] at hu
    refine hL ((?_ : _ = _).trans (map_zero _).symm)
    refine Eq.trans ?_ hu
    change _ + L _ = _ - L (0 - _)
    rw [zero_sub, map_neg, sub_neg_eq_add]
    rfl
  · change p (y.1, y.2.2.1) = p (y.1, y.2.2.1) - L (y.2.1 - τ (y.1, y.2.2.1))
    rw [(mem_flatSet_fst.1 hy).2.2, sub_self, map_zero, sub_zero]
  · refine (hG _ _).trans ((congrArg (fun a => fderiv ℝ p (q.1, q.2.1) (v, 0) - L a)
      (sub_self (fderiv ℝ τ (q.1, q.2.1) (v, 0)))).trans ?_)
    rw [map_zero, sub_zero]
    rfl

omit h in
/-- The points over the box are determined by their positions and times. -/
theorem injOn_move :
    Set.InjOn (fun x : Total n d l => ((p (x.1, x.2.2.1), x.2) : Total r d l))
      (flatSet I τ D Prod.fst) := by
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hqq
  have h₁ : q.1 = q'.1 := (hp.read q hq).symm.trans ((congrArg (fun x : Total r d l =>
    g x.toAmbient) hqq).trans (hp.read q' hq'))
  have h₂ : flatTime τ q = flatTime τ q' := congrArg Prod.snd hqq
  exact Prod.ext h₁ h₂

/-- The conditions on the map that moves the points to their positions. -/
theorem exists_local {x : Total n d l} (hx : x ∈ flatSet I τ D Prod.fst) :
    ∃ G : Ambient n d l → Fin r → ℝ, ContDiff ℝ ∞ G ∧
      (∀ u, fderiv ℝ G x.toAmbient (u, 0, 0) = 0 → u = 0) ∧
      ∀ᶠ y in 𝓝[flatSet I τ D Prod.fst] x, p (y.1, y.2.2.1) = G y.toAmbient :=
  let ⟨G, hG, hinj, heq, _⟩ := hp.exists_move h hx
  ⟨G, hG, hinj, eventually_nhdsWithin_of_forall heq⟩

/-- The points with their positions and times form a family of manifolds. -/
theorem isFamily : IsFamily n I (flatSet I τ D p) := by
  rw [← image_flatSet]
  exact h.toPBordSimplex.isFamily.image _ (fun x => hp.exists_local h) (hp.injOn_move)

/-- The vectors tangent to the family are the derivatives in the directions of `ℝ^n`. -/
theorem mem_verticalSpace_iff {q : (Fin n → ℝ) × ExtSimplex l} (hq : q ∈ timeDomain I τ D)
    (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    u ∈ verticalSpace (flatSet I τ D p) (p (q.1, q.2.1), flatTime τ q) ↔
      ∃ v, u = (fderiv ℝ p (q.1, q.2.1) (v, 0), fderiv ℝ τ (q.1, q.2.1) (v, 0)) := by
  have hx : ((q.1, flatTime τ q) : Total n d l) ∈ flatSet I τ D Prod.fst := ⟨q, hq, rfl⟩
  obtain ⟨G, hG, hinj, heq, hd⟩ := hp.exists_move h hx
  rw [← image_flatSet]
  refine (h.toPBordSimplex.isFamily.verticalSpace_image (fun x => p (x.1, x.2.2.1))
    (fun x => hp.exists_local h) (hp.injOn_move) hx hG hinj
      (eventually_nhdsWithin_of_forall heq) u).trans ⟨?_, ?_⟩
  · rintro ⟨v, hv, h₁, h₂⟩
    have hv' : v.2 = fderiv ℝ τ (q.1, q.2.1) (v.1, 0) := (h.mem_verticalSpace_iff hx v).1 hv
    refine ⟨v.1, Prod.ext (h₁.symm.trans ?_) (h₂.symm.trans hv')⟩
    rw [hv']
    exact hd v.1
  · rintro ⟨v, rfl⟩
    exact ⟨(v, fderiv ℝ τ (q.1, q.2.1) (v, 0)), (h.mem_verticalSpace_iff hx _).2 rfl, hd v, rfl⟩

/-- The vectors tangent to the family in the coordinates of `ℝ^n`. -/
def coordinates (x : flatSet I τ D p) :
    verticalSpace (flatSet I τ D p) x.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofBijective ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
    (fderiv ℝ g x.1.toAmbient).toLinearMap ∘ₗ
      (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) ∘ₗ
        Submodule.subtype _) (by
    obtain ⟨_, q, hq, rfl⟩ := x
    refine ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.bijective).comp ⟨?_, fun v => ?_⟩
    · refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => Subtype.ext ?_)
      obtain ⟨v, hv⟩ := (hp.mem_verticalSpace_iff h hq u.1).1 u.2
      have h₀ : fderiv ℝ g (p (q.1, q.2.1), τ (q.1, q.2.1), q.2.1) (u.1.1, u.1.2, 0) = 0 := hu
      rw [hv] at h₀ ⊢
      obtain rfl : v = 0 := (hp.fderiv_read h hq v).symm.trans h₀
      exact Prod.ext (map_zero _) (map_zero _)
    · exact ⟨⟨_, (hp.mem_verticalSpace_iff h hq _).2 ⟨v, rfl⟩⟩, hp.fderiv_read h hq v⟩)

end IsPositionMap

/-- The bordism of the points with times in the box, at their positions. -/
def PBordSimplex.flat (h : IsTimeMap I τ D) (hp : IsPositionMap I τ D p g) :
    PBordSimplex r n d k l :=
  (hp.isFamily h).toPBord (hp.bounded.subset (by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩))

/-- The bordism of the points with times in the box, framed by their coordinates. -/
def StrSimplex.flat (h : IsTimeMap I τ D) (hp : IsPositionMap I τ D p g) :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n d k l :=
  StrSimplex.ofContinuous (PBordSimplex.flat h hp) (fun _ => PUnit.unit) continuous_const
    (fun x => hp.coordinates h x)
    ((Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk ((PiLp.continuous_toLp 2 fun _ : Fin n => ℝ).comp
        (((hp.smooth_read.continuous_fderiv (by simp)).comp
          (Total.continuous_toAmbient.comp continuous_subtype_val.fst)).clm_apply
            (continuous_subtype_val.snd.fst.prodMk
              (continuous_subtype_val.snd.snd.prodMk continuous_const))))))

/-- The point of the graph of a framed flat bordism over a point and a vector of `ℝ^n`. -/
def flatPoint (τ : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin d → ℝ)
    (p : (Fin n → ℝ) × (Fin (l + 1) → ℝ) → Fin r → ℝ) (q : (Fin n → ℝ) × ExtSimplex l)
    (v : Fin n → ℝ) :
    GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l :=
  (((extendZero r (p (q.1, q.2.1)), flatTime τ q),
    (extendZero r (fderiv ℝ p (q.1, q.2.1) (v, 0)), fderiv ℝ τ (q.1, q.2.1) (v, 0))),
      ⟨PUnit.unit, WithLp.toLp 2 v⟩)

/-- The graph of the framing by the coordinates. -/
theorem StrSimplex.graphInf_flat (h : IsTimeMap I τ D) (hp : IsPositionMap I τ D p g) :
    (StrSimplex.flat h hp).graphInf = {z | ∃ q ∈ timeDomain I τ D, ∃ v, z = flatPoint τ p q v} := by
  ext z
  constructor
  · rintro ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    obtain ⟨q, hq, rfl⟩ := id hx
    obtain ⟨v, rfl⟩ := (hp.mem_verticalSpace_iff h hq u).1 hu
    refine ⟨q, hq, v, Prod.ext rfl ?_⟩
    exact congrArg (fun v => (⟨PUnit.unit, WithLp.toLp 2 v⟩ : Bundle.TotalSpace
      (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))))
        (hp.fderiv_read h hq v)
  · rintro ⟨q, hq, v, rfl⟩
    refine ⟨⟨((p (q.1, q.2.1), flatTime τ q), _), ⟨q, hq, rfl⟩,
      (hp.mem_verticalSpace_iff h hq _).2 ⟨v, rfl⟩⟩, Prod.ext rfl ?_⟩
    exact congrArg (fun v => (⟨PUnit.unit, WithLp.toLp 2 v⟩ : Bundle.TotalSpace
      (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))))
        (hp.fderiv_read h hq v)

end HigherBord
