import Canon.Bridge.Proofs.CGP.Graph.Frame
import Canon.Bridge.Proofs.CGP.Graph.ShearFamily
import Canon.Bridge.Proofs.CGP.Graph.SquareInverse
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.Lemmas.RibbonGraph.Tail.Legs

/-!
# Normalised squares and bands of a diagram

A diagram is put into the form in which ribbon graphs are stored with their coupons attached at
equidistant places, perpendicularly to the bases: every square is reparametrised along its
horizontal lines and every ribbon gets a side vector, a vector in its band, which at a coupon runs
along the base. Neither changes the points of the diagram. Smooth families of diagrams have
smooth families of such reparametrisations and side vectors.

## Main definitions

* `RibbonGraphB.Diagram.IsSquareShear`, `RibbonGraphB.Diagram.Realisation`.

## Main results

* `RibbonGraphB.Diagram.Family.exists_shearFamily`, `RibbonGraphB.Diagram.Family.exists_sideFamily`
* `RibbonGraphB.Diagram.exists_realisation`
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-- The equidistant place of a leg on its base of the unit square. -/
def portAt {Γ : RibbonGraphB} (ℓ : Γ.Leg) : ℝ × ℝ :=
  ((((ℓ.idx : ℕ) : ℝ) + 1) / (((Γ.legs ℓ.coupon ℓ.top).length : ℝ) + 1), level ℓ.top)

/-- The first coordinate of an equidistant place is inside the interval. -/
theorem portAt_fst_mem {Γ : RibbonGraphB} (ℓ : Γ.Leg) : (portAt ℓ).1 ∈ Ioo (0 : ℝ) 1 := by
  have h : ((ℓ.idx : ℕ) : ℝ) < ((Γ.legs ℓ.coupon ℓ.top).length : ℝ) := by
    exact_mod_cast ℓ.idx.isLt
  constructor
  · exact div_pos (by positivity) (by positivity)
  · show _ / _ < (1 : ℝ)
    rw [div_lt_one (by positivity)]
    linarith

/-- An equidistant place lies in the square. -/
theorem portAt_mem {Γ : RibbonGraphB} (ℓ : Γ.Leg) : portAt ℓ ∈ unitSquare := by
  refine ⟨Ioo_subset_Icc_self (portAt_fst_mem ℓ), ?_⟩
  show level ℓ.top ∈ Icc (0 : ℝ) 1
  cases ℓ.top <;> simp [level]

/-- Whether the ribbon of a leg points upwards at it, as a number `1` or `-1`. -/
def legSign (Γ : RibbonGraphB) (ℓ : Γ.Leg) : ℝ :=
  outward (Γ.upward (Γ.legEnd ℓ) !ℓ.top)

theorem legSign_mul_self (Γ : RibbonGraphB) (ℓ : Γ.Leg) : legSign Γ ℓ * legSign Γ ℓ = 1 := by
  unfold legSign
  cases Γ.upward (Γ.legEnd ℓ) (!ℓ.top) <;> simp [outward]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- The velocity of a ribbon in its direction. -/
def dirVel (D : Diagram A B) (r : Fin D.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  outward (D.graph.dir r) • deriv (D.strand r) s

/-- The velocity in the direction of a ribbon and its framing are independent. -/
theorem linearIndependent_dirVel (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ ![D.dirVel r s, D.framing r s] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  rw [dirVel, smul_smul] at hab
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (D.framing_independent r s hs) _ b hab
  exact ⟨(mul_eq_zero.1 h1).resolve_right (by cases D.graph.dir r <;> simp [outward]), h2⟩

/-- The functions `g` reparametrise the squares of `D` so that its ribbons are attached at the
equidistant places, running along the vertical lines there. -/
structure IsSquareShear (D : Diagram A B) (g : Fin D.graph.coupons → ℝ × ℝ → ℝ) : Prop where
  contDiff : ∀ c, ContDiff ℝ ∞ (g c)
  side : ∀ c v, g c (0, v) = 0 ∧ g c (1, v) = 1
  pos : ∀ c, ∀ p ∈ unitSquare, 0 < fderiv ℝ (g c) p (1, 0)
  port : ∀ ℓ : D.graph.Leg, g ℓ.coupon (portAt ℓ) = D.legX ℓ
  slope : ∀ ℓ : D.graph.Leg, ∃ a : ℝ,
    deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
      a • fderiv ℝ (fun q => D.plaque ℓ.coupon (shear (g ℓ.coupon) q)) (portAt ℓ) (0, 1)

section Shear

variable {D : Diagram A B} {g : Fin D.graph.coupons → ℝ × ℝ → ℝ}

/-- The differential of a reparametrised square. -/
theorem fderiv_plaque_shear (hg : ∀ c, ContDiff ℝ ∞ (g c)) (c : Fin D.graph.coupons)
    (p v : ℝ × ℝ) :
    fderiv ℝ (fun q => D.plaque c (shear (g c) q)) p v =
      fderiv ℝ (g c) p v • fderiv ℝ (D.plaque c) (shear (g c) p) (1, 0) +
        v.2 • fderiv ℝ (D.plaque c) (shear (g c) p) (0, 1) := by
  have h : HasFDerivAt (fun q => D.plaque c (shear (g c) q))
      ((fderiv ℝ (D.plaque c) (shear (g c) p)).comp (fderiv ℝ (shear (g c)) p)) p :=
    ((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt.comp p
      ((contDiff_shear (hg c)).differentiable (by simp) p).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, fderiv_shear_apply (hg c), ← map_smul, ← map_smul,
    ← map_add]
  congr 1
  simp

/-- The place of a leg is carried to the point where it is attached. -/
theorem IsSquareShear.shear_port (h : D.IsSquareShear g) (ℓ : D.graph.Leg) :
    shear (g ℓ.coupon) (portAt ℓ) = D.legBase ℓ :=
  Prod.ext (h.port ℓ) rfl

/-- The squares reparametrised are still embedded. -/
theorem IsSquareShear.plaque_injective (h : D.IsSquareShear g) {c c' : Fin D.graph.coupons}
    {p p' : ℝ × ℝ} (hp : p ∈ unitSquare) (hp' : p' ∈ unitSquare)
    (he : D.plaque c (shear (g c) p) = D.plaque c' (shear (g c') p')) : c = c' ∧ p = p' := by
  have hb := fun c => bijOn_shear (h.contDiff c) (h.side c) (h.pos c)
  obtain ⟨rfl, h2⟩ := D.plaque_injective c c' _ _ ((hb c).mapsTo hp) ((hb c').mapsTo hp') he
  exact ⟨rfl, (hb c).injOn hp hp' h2⟩

/-- The squares reparametrised are still immersed. -/
theorem IsSquareShear.plaque_immersion (h : D.IsSquareShear g) (c : Fin D.graph.coupons)
    {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    Function.Injective (fderiv ℝ (fun q => D.plaque c (shear (g c) q)) p) := by
  have e : fderiv ℝ (fun q => D.plaque c (shear (g c) q)) p =
      (fderiv ℝ (D.plaque c) (shear (g c) p)).comp (fderiv ℝ (shear (g c)) p) :=
    (((D.plaque_contDiff c).differentiable (by simp) _).hasFDerivAt.comp p
      ((contDiff_shear (h.contDiff c)).differentiable (by simp) p).hasFDerivAt).fderiv
  rw [e, ContinuousLinearMap.coe_comp]
  exact (D.plaque_immersion c _ ((bijOn_shear (h.contDiff c) (h.side c) (h.pos c)).mapsTo hp)).comp
    (injective_fderiv_shear (h.contDiff c) (h.pos c p hp))

/-- At the place of a leg the directed velocity is vertical, upwards exactly if the leg is. -/
theorem IsSquareShear.dirVel_leg (h : D.IsSquareShear g) (ℓ : D.graph.Leg) :
    ∃ b > (0 : ℝ), D.dirVel (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) =
      (legSign D.graph ℓ * b) •
        fderiv ℝ (fun q => D.plaque ℓ.coupon (shear (g ℓ.coupon) q)) (portAt ℓ) (0, 1) := by
  obtain ⟨a, ha⟩ := h.slope ℓ
  obtain ⟨-, ⟨α, β, hβ, hd⟩, -⟩ := D.isLegAt_leg ℓ
  have hd' : deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
      (-outward (D.graph.legEnd ℓ).2) •
        (α • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (1, 0) +
          (β * outward ℓ.top) • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (0, 1)) := by
    have hd2 : -outward (D.graph.legEnd ℓ).2 •
        deriv (D.strand (D.graph.legEnd ℓ).1) (level (D.graph.legEnd ℓ).2) =
          α • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (1, 0) +
            (β * outward ℓ.top) • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (0, 1) := hd
    rw [← hd2, smul_smul]
    cases (D.graph.legEnd ℓ).2 <;> simp [outward]
  have key : a = -outward (D.graph.legEnd ℓ).2 * (β * outward ℓ.top) := by
    have hv : fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ)
        (a * fderiv ℝ (g ℓ.coupon) (portAt ℓ) (0, 1), a) =
      fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ)
        (-outward (D.graph.legEnd ℓ).2 * α,
          -outward (D.graph.legEnd ℓ).2 * (β * outward ℓ.top)) := by
      have e : ∀ x y : ℝ, fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (x, y) =
          x • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (1, 0) +
            y • fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (0, 1) := fun x y => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [e (a * _) a, e (-outward _ * α), mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add,
        ← hd', ha, fderiv_plaque_shear h.contDiff, h.shear_port, one_smul]
    exact congrArg Prod.snd (D.plaque_immersion _ _ (D.legBase_mem_unitSquare ℓ) hv)
  refine ⟨β, hβ, ?_⟩
  rw [dirVel, ha, smul_smul, key, legSign]
  congr 1
  unfold upward
  cases (D.graph.legEnd ℓ).2 <;> cases D.graph.dir (D.graph.legEnd ℓ).1 <;> cases ℓ.top <;>
    simp [outward]

/-- The vector along a base of a coupon with which a band runs into the coupon at a leg. -/
def baseSide (D : Diagram A B) (g : Fin D.graph.coupons → ℝ × ℝ → ℝ) (ℓ : D.graph.Leg) :
    ℝ × ℝ × ℝ :=
  (-legSign D.graph ℓ) •
    fderiv ℝ (fun q => D.plaque ℓ.coupon (shear (g ℓ.coupon) q)) (portAt ℓ) (1, 0)

/-- The vector along the base is a side vector of the ribbon at the leg. -/
theorem IsSquareShear.det3_baseSide (h : D.IsSquareShear g) (ℓ : D.graph.Leg) :
    0 < det3 (D.dirVel (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2)) (baseSide D g ℓ)
      (D.framing (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2)) := by
  obtain ⟨b, hb, e⟩ := h.dirVel_leg ℓ
  have h3 := (D.isLegAt_leg ℓ).2.2
  rw [e, baseSide, fderiv_plaque_shear h.contDiff, fderiv_plaque_shear h.contDiff, h.shear_port]
  set U := fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (1, 0)
  set W := fderiv ℝ (D.plaque ℓ.coupon) (D.legBase ℓ) (0, 1)
  set ν := D.framing (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2)
  set gu := fderiv ℝ (g ℓ.coupon) (portAt ℓ) (1, 0)
  set gv := fderiv ℝ (g ℓ.coupon) (portAt ℓ) (0, 1)
  have e2 : det3 ((legSign D.graph ℓ * b) • (gv • U + (1 : ℝ) • W))
      ((-legSign D.graph ℓ) • (gu • U + (0 : ℝ) • W)) ν =
        (legSign D.graph ℓ * legSign D.graph ℓ) * (b * gu) * det3 U W ν := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e2, legSign_mul_self, one_mul]
  exact mul_pos (mul_pos hb (h.pos _ _ (portAt_mem ℓ))) h3

end Shear

/-- A reparametrisation of the squares of a diagram and side vectors along its ribbons, which at
the coupons run along the bases. -/
structure Realisation (D : Diagram A B) where
  /-- The horizontal coordinate of the reparametrisation of a square. -/
  g : Fin D.graph.coupons → ℝ × ℝ → ℝ
  /-- The side vectors. -/
  side : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ
  isSquareShear : D.IsSquareShear g
  side_contDiff : ∀ r, ContDiff ℝ ∞ (side r)
  side_periodic : ∀ r, D.graph.annular r = true → Function.Periodic (side r) 1
  side_pos : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < det3 (D.dirVel r s) (side r s) (D.framing r s)
  side_leg : ∀ ℓ : D.graph.Leg, ∃ c > (0 : ℝ),
    side (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) = c • baseSide D g ℓ

/-- The derivative in the parameter of a smooth family of curves is smooth. -/
theorem contDiff_deriv_slice {f : ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun s => f (p.1, s)) p.2 := by
  have e : (fun p : ℝ × ℝ => deriv (fun s => f (p.1, s)) p.2) =
      fun p => fderiv ℝ f p (0, 1) := funext fun p => by
    have hc : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
    have hg : HasFDerivAt f (fderiv ℝ f p) (p.1, p.2) := (hf.differentiable (by simp) p).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt (l := f) p.2 hg hc).deriv
  rw [e]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The derivative in the plane of a smooth family of squares is smooth in the time. -/
theorem contDiff_fderiv_slice {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (p v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (fun q => f (t, q)) p v := by
  have e : (fun t => fderiv ℝ (fun q => f (t, q)) p v) = fun t => fderiv ℝ f (t, p) (0, v) :=
    funext fun t => by
      have hc : HasFDerivAt (fun q : ℝ × ℝ => (t, q))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_prodMk_right t p
      have hg : HasFDerivAt f (fderiv ℝ f (t, p)) ((fun q : ℝ × ℝ => (t, q)) p) :=
        (hf.differentiable (by simp) _).hasFDerivAt
      have h := HasFDerivAt.comp (g := f) p hg hc
      rw [show fderiv ℝ (fun q => f (t, q)) p = _ from h.fderiv]
      rfl
  rw [e]
  exact ((hf.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
    contDiff_const

namespace Family

/-- **Reparametrisations of the squares along a smooth family.** -/
theorem exists_shearFamily (F : Family A B univ) :
    ∃ g : Fin F.graph.coupons → ℝ × ℝ × ℝ → ℝ, (∀ c, ContDiff ℝ ∞ (g c)) ∧
      ∀ t, (F.diagram t (mem_univ t)).IsSquareShear fun c q => g c (t, q) := by
  have hS : ∀ r, ContDiff ℝ ∞ (F.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.strand_contDiffOn r)
  have hN : ∀ r, ContDiff ℝ ∞ (F.framing r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.framing_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (F.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using F.plaque_contDiffOn c)
  let Dt := fun t => F.diagram t (mem_univ t)
  let x : F.graph.Leg → ℝ → ℝ := fun ℓ t => (Dt t).legX ℓ
  have hx : ∀ ℓ, ContDiff ℝ ∞ (x ℓ) := by
    intro ℓ
    refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
    obtain ⟨L, hL, hLK⟩ := exists_leftInverse_squareFamily (hP ℓ.coupon) (t₀ - 1) (t₀ + 1)
      (fun t _ q hq q' hq' h => ((Dt t).plaque_injective _ _ q q' hq hq' h).2)
      fun t _ q hq => (Dt t).plaque_immersion ℓ.coupon q hq
    have hl : ContDiff ℝ ∞ fun t => (L (t, F.strand (F.graph.legEnd ℓ).1
        (t, level (F.graph.legEnd ℓ).2))).1 :=
      contDiff_fst.comp (hL.comp (contDiff_id.prodMk ((hS _).comp (contDiff_prodMk_left _))))
    refine hl.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds (show t₀ - 1 < t₀ by linarith) (lt_add_one t₀)] with t ht
    have h1 : F.strand (F.graph.legEnd ℓ).1 (t, level (F.graph.legEnd ℓ).2) =
        F.plaque ℓ.coupon (t, (Dt t).legBase ℓ) := (Dt t).strand_legEnd ℓ
    rw [h1, hLK t ht _ ((Dt t).legBase_mem_unitSquare ℓ)]
    rfl
  let U : F.graph.Leg → ℝ → ℝ × ℝ × ℝ := fun ℓ t =>
    fderiv ℝ ((Dt t).plaque ℓ.coupon) ((Dt t).legBase ℓ) (1, 0)
  let W : F.graph.Leg → ℝ → ℝ × ℝ × ℝ := fun ℓ t =>
    fderiv ℝ ((Dt t).plaque ℓ.coupon) ((Dt t).legBase ℓ) (0, 1)
  let d : F.graph.Leg → ℝ → ℝ × ℝ × ℝ := fun ℓ t =>
    deriv ((Dt t).strand (F.graph.legEnd ℓ).1) (level (F.graph.legEnd ℓ).2)
  let ν : F.graph.Leg → ℝ → ℝ × ℝ × ℝ := fun ℓ t =>
    F.framing (F.graph.legEnd ℓ).1 (t, level (F.graph.legEnd ℓ).2)
  let k : F.graph.Leg → ℝ → ℝ := fun ℓ t =>
    det3 (d ℓ t) (W ℓ t) (ν ℓ t) / det3 (U ℓ t) (d ℓ t) (ν ℓ t)
  have hk : ∀ ℓ t, det3 (U ℓ t) (d ℓ t) (ν ℓ t) ≠ 0 ∧
      ∃ a : ℝ, d ℓ t = a • (k ℓ t • U ℓ t + W ℓ t) := by
    intro ℓ t
    have hleg : IsLegAt ((Dt t).strand (F.graph.legEnd ℓ).1) ((Dt t).framing (F.graph.legEnd ℓ).1)
        ((Dt t).plaque ℓ.coupon) (F.graph.legEnd ℓ).2 ℓ.top ((Dt t).legX ℓ) :=
      (Dt t).isLegAt_leg ℓ
    obtain ⟨-, ⟨α, β, hβ, hd⟩, hpos⟩ := hleg
    have hd' : d ℓ t = (-outward (F.graph.legEnd ℓ).2 * α) • U ℓ t +
        (-outward (F.graph.legEnd ℓ).2 * (β * outward ℓ.top)) • W ℓ t := by
      have hd2 : -outward (F.graph.legEnd ℓ).2 • d ℓ t =
          α • U ℓ t + (β * outward ℓ.top) • W ℓ t := hd
      rw [mul_smul, mul_smul, ← smul_add, ← hd2, smul_smul]
      cases (F.graph.legEnd ℓ).2 <;> simp [outward]
    have hw : -outward (F.graph.legEnd ℓ).2 * (β * outward ℓ.top) ≠ 0 := by
      cases (F.graph.legEnd ℓ).2 <;> cases ℓ.top <;> simp [outward, hβ.ne']
    have hUW : det3 (U ℓ t) (W ℓ t) (ν ℓ t) ≠ 0 := hpos.ne'
    simp only [k, hd']
    set w := -outward (F.graph.legEnd ℓ).2 * (β * outward ℓ.top)
    set a := -outward (F.graph.legEnd ℓ).2 * α
    have e1 : det3 (U ℓ t) (a • U ℓ t + w • W ℓ t) (ν ℓ t) =
        w * det3 (U ℓ t) (W ℓ t) (ν ℓ t) := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have e2 : det3 (a • U ℓ t + w • W ℓ t) (W ℓ t) (ν ℓ t) =
        a * det3 (U ℓ t) (W ℓ t) (ν ℓ t) := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    refine ⟨e1 ▸ mul_ne_zero hw hUW, w, ?_⟩
    rw [e1, e2, mul_div_mul_right _ _ hUW, smul_add, smul_smul, mul_div_cancel₀ _ hw]
  have hks : ∀ ℓ, ContDiff ℝ ∞ (k ℓ) := by
    intro ℓ
    have hb : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun t =>
        fderiv ℝ ((Dt t).plaque ℓ.coupon) ((Dt t).legBase ℓ) v := fun v => by
      have e : (fun t => fderiv ℝ ((Dt t).plaque ℓ.coupon) ((Dt t).legBase ℓ) v) =
          fun t => fderiv ℝ (F.plaque ℓ.coupon) (t, x ℓ t, level ℓ.top) (0, v) := funext fun t => by
        have hg : HasFDerivAt (F.plaque ℓ.coupon) (fderiv ℝ (F.plaque ℓ.coupon)
            (t, (Dt t).legBase ℓ)) ((fun q : ℝ × ℝ => (t, q)) ((Dt t).legBase ℓ)) :=
          ((hP _).differentiable (by simp) _).hasFDerivAt
        have h := HasFDerivAt.comp (g := F.plaque ℓ.coupon) ((Dt t).legBase ℓ) hg
          (hasFDerivAt_prodMk_right t _)
        rw [show fderiv ℝ ((Dt t).plaque ℓ.coupon) ((Dt t).legBase ℓ) = _ from h.fderiv]
        rfl
      rw [e]
      exact (((hP _).fderiv_right (m := ∞) (by simp)).comp
        (contDiff_id.prodMk ((hx ℓ).prodMk contDiff_const))).clm_apply contDiff_const
    have h1 : ContDiff ℝ ∞ (d ℓ) :=
      (contDiff_deriv_slice (hS (F.graph.legEnd ℓ).1)).comp (contDiff_prodMk_left _)
    have h2 : ContDiff ℝ ∞ (U ℓ) := hb (1, 0)
    have h3 : ContDiff ℝ ∞ (W ℓ) := hb (0, 1)
    have h4 : ContDiff ℝ ∞ (ν ℓ) := (hN _).comp (contDiff_prodMk_left _)
    refine ContDiff.div ?_ ?_ fun t => (hk ℓ t).1 <;>
      · unfold det3
        fun_prop
  have : ∀ c, ∃ G : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ t,
      (∀ v, G (t, 0, v) = 0 ∧ G (t, 1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ (fun q => G (t, q)) p (1, 0)) ∧
      ∀ (b : Bool) (i : Fin (F.graph.legs c b).length),
        G (t, portAt (Γ := F.graph) ⟨c, b, i⟩) = x ⟨c, b, i⟩ t ∧
          fderiv ℝ (fun q => G (t, q)) (portAt (Γ := F.graph) ⟨c, b, i⟩) (0, 1) =
            k ⟨c, b, i⟩ t := by
    intro c
    refine exists_baseShearFamily (n := fun b => (F.graph.legs c b).length)
      (fun b i => (portAt (Γ := F.graph) ⟨c, b, i⟩).1) (fun b i => x ⟨c, b, i⟩)
      (fun b i => k ⟨c, b, i⟩) (fun b i j hij => ?_)
      (fun t b i j hij => (Dt t).legX_lt_legX (c := c) hij)
      (fun b i => portAt_fst_mem _) (fun t b i => (Dt t).legX_mem_Ioo _)
      (fun b i => hx _) fun b i => hks _
    have h : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 (by linarith)
  choose g hg hprop using this
  have hgt : ∀ t c, ContDiff ℝ ∞ fun q : ℝ × ℝ => g c (t, q) := fun t c =>
    (hg c).comp (contDiff_prodMk_right t)
  refine ⟨g, hg, fun t => ⟨hgt t, fun c v => (hprop c t).1 v, fun c => (hprop c t).2.1,
    fun ℓ => ((hprop ℓ.coupon t).2.2 ℓ.top ℓ.idx).1, fun ℓ => ?_⟩⟩
  obtain ⟨-, a, ha⟩ := hk ℓ t
  refine ⟨a, ha.trans (congrArg (a • ·) ?_)⟩
  have e : shear (fun q => g ℓ.coupon (t, q)) (portAt ℓ) = (Dt t).legBase ℓ :=
    Prod.ext ((hprop ℓ.coupon t).2.2 ℓ.top ℓ.idx).1 rfl
  have h := fderiv_plaque_shear (D := Dt t) (g := fun c q => g c (t, q)) (hgt t) ℓ.coupon
    (portAt ℓ) (0, 1)
  refine Eq.trans ?_ h.symm
  have h2 := ((hprop ℓ.coupon t).2.2 ℓ.top ℓ.idx).2
  rw [e]
  exact (congrArg₂ (· + ·) (congrArg (· • _) h2.symm) (one_smul ℝ _).symm)

/-- **Side vectors along a smooth family** with a smooth family of reparametrisations of its
squares. -/
theorem exists_sideFamily (F : Family A B univ) {g : Fin F.graph.coupons → ℝ × ℝ × ℝ → ℝ}
    (hgs : ∀ c, ContDiff ℝ ∞ (g c))
    (hg : ∀ t, (F.diagram t (mem_univ t)).IsSquareShear fun c q => g c (t, q)) :
    ∃ side : Fin F.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ, (∀ r, ContDiff ℝ ∞ (side r)) ∧
      ∀ t, ∃ R : (F.diagram t (mem_univ t)).Realisation, (R.g = fun c q => g c (t, q)) ∧
        R.side = fun r s => side r (t, s) := by
  have hS : ∀ r, ContDiff ℝ ∞ (F.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.strand_contDiffOn r)
  have hF : ∀ r, ContDiff ℝ ∞ (F.framing r) := fun r =>
    contDiffOn_univ.1 (by simpa using F.framing_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (F.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using F.plaque_contDiffOn c)
  set T : Fin F.graph.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    outward (F.graph.dir r) • deriv (fun s => F.strand r (p.1, s)) p.2
  have hT : ∀ r, ContDiff ℝ ∞ (T r) := fun r => (contDiff_deriv_slice (hS r)).const_smul _
  have hTD : ∀ r t s, (F.diagram t (mem_univ t)).dirVel r s = T r (t, s) := fun r t s => rfl
  have hI : ∀ r t, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![T r (t, s), F.framing r (t, s)] :=
    fun r t s hs => (F.diagram t (mem_univ t)).linearIndependent_dirVel r hs
  have hend : ∀ (r : Fin F.graph.ribbons) (e : Bool), ∃ L : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ L ∧
      (∀ t, 0 < det3 (T r (t, level e)) (L t) (F.framing r (t, level e))) ∧
      ∀ ℓ : F.graph.Leg, F.graph.legEnd ℓ = (r, e) →
        ∀ t, L t = baseSide (F.diagram t (mem_univ t)) (fun c q => g c (t, q)) ℓ := by
    intro r e
    by_cases h : ∃ ℓ : F.graph.Leg, F.graph.legEnd ℓ = (r, e)
    · obtain ⟨ℓ, hℓ⟩ := h
      refine ⟨fun t => baseSide (F.diagram t (mem_univ t)) (fun c q => g c (t, q)) ℓ, ?_,
        fun t => ?_, fun ℓ' hℓ' t => ?_⟩
      · refine ContDiff.const_smul (-legSign F.graph ℓ) ?_
        exact contDiff_fderiv_slice
          (f := fun x => F.plaque ℓ.coupon (x.1, g ℓ.coupon x, x.2.2))
          ((hP _).comp (contDiff_fst.prodMk
            ((hgs _).prodMk (contDiff_snd.comp contDiff_snd)))) (portAt ℓ) (1, 0)
      · have h := (hg t).det3_baseSide ℓ
        have e' : (F.diagram t (mem_univ t)).graph.legEnd ℓ = (r, e) := hℓ
        rw [e'] at h
        exact h
      · rw [F.graph.legEnd_injective (hℓ'.trans hℓ.symm)]
    · refine ⟨fun t => cross3 (F.framing r (t, level e)) (T r (t, level e)), ?_, fun t => ?_,
        fun ℓ hℓ => absurd ⟨ℓ, hℓ⟩ h⟩
      · exact ContDiff.cross3 ((hF r).comp (contDiff_prodMk_left _))
          ((hT r).comp (contDiff_prodMk_left _))
      · exact det3_cross3_middle_pos (hI r t _ (by cases e <;> simp [level]))
  choose L hL hLpos hLleg using hend
  choose S hS' hS0 hS1 hSpos using fun r =>
    RibbonGraphB.exists_sideFamily (hT r) (hF r) (hI r) (hL r false) (hL r true)
      (by simpa [level] using hLpos r false) (by simpa [level] using hLpos r true)
  refine ⟨fun r p => if F.graph.annular r then cross3 (F.framing r p) (T r p) else S r p,
    fun r => ?_, fun t => ⟨⟨fun c q => g c (t, q), _, hg t, fun r => ?_, fun r hr s => ?_,
      fun r s hs => ?_,
      fun ℓ => ⟨1, one_pos, ?_⟩⟩, rfl, rfl⟩⟩
  · by_cases hr : F.graph.annular r = true <;> simp only [hr, if_true, Bool.false_eq_true, if_false]
    · exact ContDiff.cross3 (hF r) (hT r)
    · exact hS' r
  · show ContDiff ℝ ∞ fun s => if F.graph.annular r then cross3 (F.framing r (t, s)) (T r (t, s))
      else S r (t, s)
    by_cases hr : F.graph.annular r = true <;> simp only [hr, if_true, Bool.false_eq_true, if_false]
    · exact ContDiff.cross3 ((hF r).comp (contDiff_prodMk_right t))
        ((hT r).comp (contDiff_prodMk_right t))
    · exact (hS' r).comp (contDiff_prodMk_right t)
  · obtain ⟨hp1, hp2⟩ := (F.diagram t (mem_univ t)).annular_periodic r hr
    have e1 : T r (t, s + 1) = T r (t, s) := by
      show outward (F.graph.dir r) • deriv ((F.diagram t (mem_univ t)).strand r) (s + 1) = _
      rw [deriv_add_one_of_periodic hp1]
      rfl
    have e2 : F.framing r (t, s + 1) = F.framing r (t, s) := hp2 s
    show (if F.graph.annular r then cross3 (F.framing r (t, s + 1)) (T r (t, s + 1))
      else S r (t, s + 1)) = if F.graph.annular r then cross3 (F.framing r (t, s)) (T r (t, s))
      else S r (t, s)
    have hr' : F.graph.annular r = true := hr
    simp only [hr', if_true, e1, e2]
  · show 0 < det3 (T r (t, s)) (if F.graph.annular r then cross3 (F.framing r (t, s)) (T r (t, s))
      else S r (t, s)) (F.framing r (t, s))
    split
    · exact det3_cross3_middle_pos (hI r t s hs)
    · exact hSpos r t s hs
  · have ha := F.graph.annular_legEnd ℓ
    have hl := hLleg (F.graph.legEnd ℓ).1 (F.graph.legEnd ℓ).2 ℓ rfl t
    rw [one_smul]
    show (if F.graph.annular (F.graph.legEnd ℓ).1 then _ else _) = _
    rw [if_neg (by simp [ha]), ← hl]
    cases h2 : (F.graph.legEnd ℓ).2
    · simpa [level, h2] using hS0 (F.graph.legEnd ℓ).1 t
    · simpa [level, h2] using hS1 (F.graph.legEnd ℓ).1 t

end Family

/-- The family that stays at one diagram. -/
def constFamily (D : Diagram A B) : Family A B univ where
  graph := D.graph
  colouring := D.colouring
  strand r p := D.strand r p.2
  framing r p := D.framing r p.2
  plaque c p := D.plaque c p.2
  strand_contDiffOn r := ((D.strand_contDiff r).comp contDiff_snd).contDiffOn
  framing_contDiffOn r := ((D.framing_contDiff r).comp contDiff_snd).contDiffOn
  plaque_contDiffOn c := ((D.plaque_contDiff c).comp contDiff_snd).contDiffOn
  exists_diagram _ _ := ⟨D, rfl⟩

/-- **Every diagram has a normalised form.** -/
theorem exists_realisation (D : Diagram A B) : Nonempty D.Realisation := by
  have e : ∀ t, (constFamily D).diagram t (mem_univ t) = D :=
    fun t => ((constFamily D).eq_diagram (mem_univ t) rfl).symm
  obtain ⟨g, hgs, hg⟩ := Family.exists_shearFamily (constFamily D)
  obtain ⟨_, _, h⟩ := Family.exists_sideFamily (constFamily D) hgs hg
  obtain ⟨R, -⟩ := h 0
  exact ⟨e 0 ▸ R⟩

end Diagram

end RibbonGraphB

end
