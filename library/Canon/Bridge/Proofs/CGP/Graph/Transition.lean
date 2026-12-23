import Canon.Bridge.Proofs.CGP.Graph.SquareInverse
import Canon.Bridge.Proofs.CGP.Graph.Strands
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Cores

/-!
# A map of space that takes one diagram onto another

A map `θ`, smooth, injective and orientation preserving near the diagram `D'`, takes it onto the
diagram `D`: ribbons to ribbons with their directions and framing classes, and squares to squares
up to changes of parameter of coupons.  Then the legs correspond, and two embeddings of the
diagrams into a manifold that commute with `θ` give embedded graphs that the identity carries
one onto the other.

## Main definitions

* `RibbonGraphB.Diagram.IsMoved`: such a map.

## Main results

* `RibbonGraphB.Diagram.IsMoved.exists_leg`: the legs correspond.
* `RibbonGraphB.Diagram.IsMoved.isCarriedBy`: the embedded graphs agree.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace RibbonGraphB

/-- Changes of parameter of a coupon keep the four corners. -/
theorem coupon_reparam_corner {ρ : unitSquare ≃ₜ unitSquare}
    (hb : ∀ q : unitSquare, ((ρ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((ρ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1))
    (hm : ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
      (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
        (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (ρ q : ℝ × ℝ).1 ≤ (ρ q' : ℝ × ℝ).1)
    (q : unitSquare) (h1 : (q : ℝ × ℝ).1 = 0 ∨ (q : ℝ × ℝ).1 = 1)
    (h2 : (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1) : ρ q = q := by
  have hsnd : (ρ q : ℝ × ℝ).2 = (q : ℝ × ℝ).2 := by
    rcases h2 with h | h <;> rw [h]
    exacts [(hb q).1.2 h, (hb q).2.2 h]
  have hsymm : (ρ.symm q : ℝ × ℝ).2 = (q : ℝ × ℝ).2 := by
    have hb' := hb (ρ.symm q)
    rw [ρ.apply_symm_apply] at hb'
    rcases h2 with h | h <;> rw [h]
    exacts [hb'.1.1 h, hb'.2.1 h]
  have hfst : (ρ q : ℝ × ℝ).1 = (q : ℝ × ℝ).1 := by
    rcases h1 with h | h <;> rw [h]
    · refine le_antisymm ?_ (ρ q).2.1.1
      have := hm q (ρ.symm q) hsymm.symm h2 (h.le.trans (ρ.symm q).2.1.1)
      rwa [ρ.apply_symm_apply, h] at this
    · refine le_antisymm (ρ q).2.1.2 ?_
      have := hm (ρ.symm q) q hsymm (hsymm.symm ▸ h2) ((ρ.symm q).2.1.2.trans h.ge)
      rwa [ρ.apply_symm_apply, h] at this
  exact Subtype.ext (Prod.ext hfst hsnd)

/-- The point with a given abscissa on a base of the square. -/
def basePoint (top : Bool) (x : ℝ) : unitSquare :=
  ⟨(projIcc (0 : ℝ) 1 zero_le_one x, level top),
    Subtype.prop _, by show level top ∈ Icc (0 : ℝ) 1; cases top <;> simp [level]⟩

/-- The point over an abscissa in the interval. -/
theorem basePoint_coe {top : Bool} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (basePoint top x : ℝ × ℝ) = (x, level top) := by
  simp [basePoint, projIcc_of_mem, hx]

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- The map `θ` takes the diagram `D'` onto the diagram `D`, its coupons by `e`. -/
structure IsMoved (D' : Diagram A' B') (D : Diagram A B) (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (V : Set (ℝ × ℝ × ℝ)) (e : Fin D'.graph.coupons ≃ Fin D.graph.coupons) : Prop where
  isOpen : IsOpen V
  support_subset : D'.support ⊆ V
  contDiffOn : ContDiffOn ℝ ∞ θ V
  injOn : InjOn θ V
  det_pos : ∀ p ∈ V, 0 < det3 (fderiv ℝ θ p (1, 0, 0)) (fderiv ℝ θ p (0, 1, 0))
    (fderiv ℝ θ p (0, 0, 1))
  strand : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, ∃ r, ∃ s ∈ Icc (0 : ℝ) 1,
    D.strand r s = θ (D'.strand r' s') ∧
      (∃ a > (0 : ℝ), fderiv ℝ θ (D'.strand r' s') (D'.dirVel r' s') = a • D.dirVel r s) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ,
        fderiv ℝ θ (D'.strand r' s') (D'.framing r' s') = b • D.framing r s + c • D.dirVel r s
  strand_surj : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ r', ∃ s' ∈ Icc (0 : ℝ) 1,
    θ (D'.strand r' s') = D.strand r s
  coupon : ∀ c', IsSameCoupon (unitSquare.domRestrict (D.plaque (e c')))
    (θ ∘ unitSquare.domRestrict (D'.plaque c'))

variable {D' : Diagram A' B'} {D : Diagram A B} {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {V : Set (ℝ × ℝ × ℝ)} {e : Fin D'.graph.coupons ≃ Fin D.graph.coupons}

/-- A position of a leg is a point of a base where a ribbon ends. -/
theorem mem_legPos_iff (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool} {x : ℝ} :
    x ∈ D.legPos c top ↔ x ∈ Icc (0 : ℝ) 1 ∧
      ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = D.plaque c (x, level top) := by
  constructor
  · intro hx
    refine ⟨Ioo_subset_Icc_self (D.legPos_mem_Ioo c top hx), ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
    let ℓ : D.graph.Leg := ⟨c, top, i.cast (D.length_legPos c top)⟩
    refine ⟨_, _, ?_, (D.strand_legEnd ℓ).trans ?_⟩
    · cases (D.graph.legEnd ℓ).2 <;> simp [level]
    · rw [legBase, legX_eq_get]
      rfl
  · rintro ⟨hx, r, s, hs, h⟩
    have hq : (x, level top) ∈ unitSquare :=
      ⟨hx, by show level top ∈ Icc (0 : ℝ) 1; cases top <;> simp [level]⟩
    obtain ⟨ℓ, rfl, -, -, hq'⟩ := D.exists_leg_of_strand_eq_plaque hs hq h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj hq'
    have : top = ℓ.top := by
      cases top <;> cases hℓ : ℓ.top <;> simp [hℓ, level] at h2 ⊢
    rw [this]
    exact D.legX_mem_legPos ℓ

namespace IsMoved

/-- The map is differentiable near the diagram. -/
theorem differentiableAt (h : IsMoved D' D θ V e) {p : ℝ × ℝ × ℝ} (hp : p ∈ V) :
    DifferentiableAt ℝ θ p :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)

/-- A point of a square lies in the domain. -/
theorem plaque_mem (h : IsMoved D' D θ V e) (c' : Fin D'.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : D'.plaque c' q ∈ V :=
  h.support_subset (Or.inr (mem_iUnion.2 ⟨c', mem_image_of_mem _ hq⟩))

/-- **The legs correspond, in their orders.** -/
theorem exists_leg (h : IsMoved D' D θ V e) (ℓ' : D'.graph.Leg) :
    ∃ ℓ : D.graph.Leg, ℓ.coupon = e ℓ'.coupon ∧ ℓ.top = ℓ'.top ∧ (ℓ.idx : ℕ) = ℓ'.idx ∧
      (D.graph.legs ℓ.coupon ℓ.top).length = (D'.graph.legs ℓ'.coupon ℓ'.top).length ∧
        D.plaque ℓ.coupon (D.legBase ℓ) = θ (D'.plaque ℓ'.coupon (D'.legBase ℓ')) := by
  obtain ⟨c', top, i⟩ := ℓ'
  obtain ⟨σ, hσ, hb, hm⟩ := h.coupon c'
  set f : ℝ → ℝ := fun x => (σ (basePoint top x) : ℝ × ℝ).1
  have hlev : ∀ q : unitSquare, (q : ℝ × ℝ).2 = level top → (σ q : ℝ × ℝ).2 = level top := by
    intro q hq
    cases top
    · exact (hb q).1.2 hq
    · exact (hb q).2.2 hq
  have hfpt : ∀ x, (σ (basePoint top x) : ℝ × ℝ) = (f x, level top) := fun x =>
    Prod.ext rfl (hlev _ rfl)
  have hθ : ∀ x ∈ Icc (0 : ℝ) 1,
      D.plaque (e c') (f x, level top) = θ (D'.plaque c' (x, level top)) := by
    intro x hx
    have := hσ (basePoint top x)
    simp only [Function.comp_apply, Set.domRestrict_apply, hfpt, basePoint_coe hx] at this
    exact this.symm
  have hor : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hmono : StrictMonoOn f (Icc 0 1) := by
    intro x hx y hy hxy
    refine lt_of_le_of_ne (hm (basePoint top x) (basePoint top y) rfl hor ?_) fun he => hxy.ne ?_
    · show (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ projIcc (0 : ℝ) 1 zero_le_one y
      rw [projIcc_of_mem _ hx, projIcc_of_mem _ hy]
      exact hxy.le
    · have := congrArg Subtype.val (σ.injective (Subtype.ext ((hfpt x).trans
        ((congrArg (·, level top) he).trans (hfpt y).symm))))
      rw [basePoint_coe hx, basePoint_coe hy] at this
      exact congrArg Prod.fst this
  have hlist : (D'.legPos c' top).map f = D.legPos (e c') top := by
    refine List.SortedLT.eq_of_mem_iff ?_ (D.legPos_sortedLT _ _) fun y => ?_
    · refine List.Pairwise.sortedLT (List.pairwise_map.2 ?_)
      exact (D'.legPos_sortedLT c' top).pairwise.imp_of_mem fun ha hb hab =>
        hmono (Ioo_subset_Icc_self (D'.legPos_mem_Ioo _ _ ha))
          (Ioo_subset_Icc_self (D'.legPos_mem_Ioo _ _ hb)) hab
    rw [List.mem_map, D.mem_legPos_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, r', s', hs', hxs⟩ := D'.mem_legPos_iff.1 hx
      obtain ⟨r, s, hs, hrs, -⟩ := h.strand r' s' hs'
      exact ⟨(σ (basePoint top x)).2.1, r, s, hs, by rw [hθ x hx, hrs, hxs]⟩
    · rintro ⟨hy, r, s, hs, hys⟩
      obtain ⟨r', s', hs', hrs⟩ := h.strand_surj r s hs
      set q := σ.symm (basePoint top y)
      have hq2 : (q : ℝ × ℝ).2 = level top := by
        have hb' := hb q
        rw [σ.apply_symm_apply] at hb'
        cases top
        · exact hb'.1.1 rfl
        · exact hb'.2.1 rfl
      have hqp : basePoint top (q : ℝ × ℝ).1 = q :=
        Subtype.ext ((basePoint_coe q.2.1).trans (Prod.ext rfl hq2.symm))
      have hfy : f (q : ℝ × ℝ).1 = y := by
        show (σ (basePoint top (q : ℝ × ℝ).1) : ℝ × ℝ).1 = y
        rw [hqp, σ.apply_symm_apply, basePoint_coe hy]
      refine ⟨(q : ℝ × ℝ).1, D'.mem_legPos_iff.2 ⟨q.2.1, r', s', hs', ?_⟩, hfy⟩
      refine h.injOn (h.support_subset (D'.strand_mem_support_or r' (Or.inr hs')))
        (h.plaque_mem c' ⟨q.2.1, hq2 ▸ q.2.2⟩) ?_
      rw [hrs, hys, ← hθ _ q.2.1, hfy]
  have hlen : (D.graph.legs (e c') top).length = (D'.graph.legs c' top).length := by
    rw [← D.length_legPos, ← hlist, List.length_map, D'.length_legPos]
  refine ⟨⟨e c', top, i.cast hlen.symm⟩, rfl, rfl, rfl, hlen, ?_⟩
  have hX : D.legX ⟨e c', top, i.cast hlen.symm⟩ = f (D'.legX ⟨c', top, i⟩) := by
    rw [legX_eq_get, legX_eq_get, List.get_eq_getElem, List.get_eq_getElem,
      List.getElem_of_eq hlist.symm, List.getElem_map]
    rfl
  show D.plaque (e c') (D.legX _, level top) = _
  rw [hX, hθ _ (Ioo_subset_Icc_self (D'.legX_mem_Ioo _))]
  rfl

variable (h : IsMoved D' D θ V e) (R' : D'.Realisation) (R : D.Realisation)

include h

/-- A valid parameter of `D'` goes to one of `D`. -/
theorem exists_param_image {r' : Fin D'.graph.ribbons} {s' : ℝ} (hs' : D'.IsParam r' s') :
    ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, D.strand r s = θ (D'.strand r' s') ∧
      (∃ a > (0 : ℝ), fderiv ℝ θ (D'.strand r' s') (D'.dirVel r' s') = a • D.dirVel r s) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ,
        fderiv ℝ θ (D'.strand r' s') (D'.framing r' s') = b • D.framing r s + c • D.dirVel r s := by
  obtain ⟨s₀, hs₀, he⟩ := D'.exists_param hs'
  have hh := h.strand r' s₀ hs₀
  rw [he _ fun hr => (D'.annular_periodic r' hr).1, he _ fun hr => D'.periodic_dirVel hr,
    he _ fun hr => (D'.annular_periodic r' hr).2] at hh
  exact hh

/-- The pushed side vector is a side vector of the image ribbon. -/
theorem det3_pushed_side {r' : Fin D'.graph.ribbons} {s' : ℝ} (hs' : D'.IsParam r' s')
    {r : Fin D.graph.ribbons} {s : ℝ} (hs : D.IsParam r s)
    (he : D.strand r s = θ (D'.strand r' s')) :
    0 < det3 (D.dirVel r s) (fderiv ℝ θ (D'.strand r' s') (R'.side r' s')) (D.framing r s) ∧
      ∃ a > (0 : ℝ), fderiv ℝ θ (D'.strand r' s') (D'.dirVel r' s') = a • D.dirVel r s := by
  obtain ⟨r₁, s₁, hs₁, h1, ⟨a, ha, hv⟩, b, hb, c, hn⟩ := h.exists_param_image hs'
  obtain ⟨rfl, hf⟩ := D.eq_apply_of_strand_eq hs (Or.inr hs₁) (he.trans h1.symm)
  rw [← hf _ fun hr => D.periodic_dirVel hr] at hv hn
  rw [← hf _ fun hr => (D.annular_periodic r hr).2] at hn
  refine ⟨?_, a, ha, hv⟩
  have hp : D'.strand r' s' ∈ V := h.support_subset (D'.strand_mem_support_or r' hs')
  obtain ⟨s₀, hs₀, he'⟩ := D'.exists_param hs'
  have hpos := R'.side_pos r' s₀ hs₀
  rw [he' _ fun hr => D'.periodic_dirVel hr, he' _ fun hr => R'.side_periodic r' hr,
    he' _ fun hr => (D'.annular_periodic r' hr).2] at hpos
  have hm := mul_pos (h.det_pos _ hp) hpos
  rw [← det3_map, hv, hn] at hm
  have e2 : det3 (a • D.dirVel r s) (fderiv ℝ θ (D'.strand r' s') (R'.side r' s'))
      (b • D.framing r s + c • D.dirVel r s) =
      (a * b) * det3 (D.dirVel r s) (fderiv ℝ θ (D'.strand r' s') (R'.side r' s'))
        (D.framing r s) := by
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e2] at hm
  exact pos_of_mul_pos_right hm (mul_pos ha hb).le

/-- **The change of parameter of a coupon.** -/
theorem exists_reparam (c' : Fin D'.graph.coupons) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ BijOn ρ unitSquare unitSquare ∧
      (∀ q ∈ unitSquare, θ (D'.plaque c' (shear (R'.g c') q)) =
        D.plaque (e c') (shear (R.g (e c')) (ρ q))) ∧
      (∀ a b : ℝ, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → ρ (a, b) = (a, b)) ∧
      ∀ ℓ' : D'.graph.Leg, ℓ'.coupon = c' → ρ (portAt ℓ') = portAt ℓ' ∧
        ∃ μ : ℝ, fderiv ℝ θ (D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2))
          (fderiv ℝ (fun q => D'.plaque c' (shear (R'.g c') q)) (portAt ℓ') (1, 0)) =
          μ • fderiv ℝ (fun q => D.plaque (e c') (shear (R.g (e c')) q)) (portAt ℓ') (1, 0) := by
  set K' := fun q => D'.plaque c' (shear (R'.g c') q)
  set K := fun q => D.plaque (e c') (shear (R.g (e c')) q)
  have hS' := bijOn_shear (R'.isSquareShear.contDiff c') (R'.isSquareShear.side c')
    (R'.isSquareShear.pos c')
  have hS := bijOn_shear (R.isSquareShear.contDiff (e c')) (R.isSquareShear.side (e c'))
    (R.isSquareShear.pos (e c'))
  have hKs : ContDiff ℝ ∞ K :=
    (D.plaque_contDiff _).comp (contDiff_shear (R.isSquareShear.contDiff _))
  have hKs' : ContDiff ℝ ∞ K' :=
    (D'.plaque_contDiff _).comp (contDiff_shear (R'.isSquareShear.contDiff _))
  obtain ⟨L, hL, hLK⟩ := exists_leftInverse_square hKs
    (fun p hp q hq hpq => (R.isSquareShear.plaque_injective hp hq hpq).2)
    fun p hp => R.isSquareShear.plaque_immersion _ hp
  obtain ⟨κ, hκ, hκid, hκV⟩ := R'.exists_clamp (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (ψ := id) (U := V)
    ⟨h.isOpen, contMDiff_id.contMDiffOn, injOn_id _, fun p _ => by
      rw [mfderiv_id]; exact fun a b hab => hab⟩ h.support_subset c'
  set ρ := fun q => L (θ (K' (κ q)))
  have hρ : ContDiff ℝ ∞ ρ :=
    hL.comp (h.contDiffOn.comp_contDiff (hKs'.comp hκ) hκV)
  obtain ⟨σ, hσ, hb, hm⟩ := h.coupon c'
  have key : ∀ q (hq : q ∈ unitSquare), ρ q ∈ unitSquare ∧ θ (K' q) = K (ρ q) ∧
      shear (R.g (e c')) (ρ q) = σ ⟨shear (R'.g c') q, hS'.mapsTo hq⟩ := by
    intro q hq
    obtain ⟨p, hp, hpe⟩ := hS.surjOn (σ ⟨shear (R'.g c') q, hS'.mapsTo hq⟩).2
    have h1 : θ (K' q) = K p := by
      refine (hσ ⟨shear (R'.g c') q, hS'.mapsTo hq⟩).trans ?_
      show D.plaque (e c') _ = D.plaque (e c') _
      rw [hpe]
    have h2 : ρ q = p := by
      show L (θ (K' (κ q))) = p
      rw [hκid hq]
      exact (congrArg L h1).trans (hLK p hp)
    exact h2.symm ▸ ⟨hp, h1, hpe⟩
  refine ⟨ρ, hρ, ⟨fun q hq => (key q hq).1, fun q hq q' hq' hqq => ?_, fun p hp => ?_⟩,
    fun q hq => (key q hq).2.1, fun a b ha hb' => ?_, fun ℓ' hℓ' => ?_⟩
  · have h1 := (key q hq).2.2
    rw [hqq, (key q' hq').2.2] at h1
    exact hS'.injOn hq hq' (congrArg Subtype.val (σ.injective (Subtype.ext h1))).symm
  · obtain ⟨q, hq, hqe⟩ := hS'.surjOn (σ.symm ⟨shear (R.g (e c')) p, hS.mapsTo hp⟩).2
    refine ⟨q, hq, hS.injOn (key q hq).1 hp ?_⟩
    rw [(key q hq).2.2, show (⟨shear (R'.g c') q, hS'.mapsTo hq⟩ : unitSquare) =
      σ.symm ⟨shear (R.g (e c')) p, hS.mapsTo hp⟩ from Subtype.ext hqe, σ.apply_symm_apply]
  · have hq : (a, b) ∈ unitSquare := by
      rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl <;> simp [unitSquare]
    have hfix : ∀ g : ℝ × ℝ → ℝ, (∀ v, g (0, v) = 0 ∧ g (1, v) = 1) →
        shear g (a, b) = (a, b) := fun g hg => by
      rcases ha with rfl | rfl <;> simp [shear, (hg b).1, (hg b).2]
    refine hS.injOn (key _ hq).1 hq ?_
    rw [(key _ hq).2.2, hfix _ (R.isSquareShear.side _), coupon_reparam_corner hb hm _ ?_ ?_]
    · exact hfix _ (R'.isSquareShear.side _)
    · show (shear (R'.g c') (a, b)).1 = 0 ∨ (shear (R'.g c') (a, b)).1 = 1
      rw [hfix _ (R'.isSquareShear.side _)]
      exact ha
    · exact hb'
  · subst hℓ'
    obtain ⟨ℓ, hc, ht, hi, hlen, hθ⟩ := h.exists_leg ℓ'
    have hport : portAt ℓ = portAt ℓ' := by
      unfold portAt
      rw [hi, hlen, ht]
    have hq := portAt_mem ℓ'
    have hfix : ρ (portAt ℓ') = portAt ℓ' := by
      have h1 := (key _ hq).2.1
      rw [show K' (portAt ℓ') = D'.plaque ℓ'.coupon (D'.legBase ℓ') from
        congrArg _ (R'.isSquareShear.shear_port ℓ'), ← hθ, ← R.isSquareShear.shear_port ℓ] at h1
      obtain ⟨-, h2⟩ := R.isSquareShear.plaque_injective (c := ℓ.coupon) (c' := e ℓ'.coupon)
        (portAt_mem ℓ) (key _ hq).1 h1
      rw [← h2, hport]
    refine ⟨hfix, (fderiv ℝ ρ (portAt ℓ') (1, 0)).1, ?_⟩
    -- the derivative along the base has no second coordinate
    have h20 : (fderiv ℝ ρ (portAt ℓ') (1, 0)).2 = 0 := by
      have hd : HasDerivAt (fun u : ℝ => (ρ (u, level ℓ'.top)).2)
          (fderiv ℝ ρ (portAt ℓ') (1, 0)).2 (portAt ℓ').1 := by
        have hc : HasDerivAt (fun u : ℝ => (u, level ℓ'.top)) ((1 : ℝ), (0 : ℝ)) (portAt ℓ').1 :=
          HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
        have hg : HasFDerivAt ρ (fderiv ℝ ρ (portAt ℓ')) ((portAt ℓ').1, level ℓ'.top) :=
          ((hρ.differentiable (by simp)) (portAt ℓ')).hasFDerivAt
        have h1 : HasDerivAt (fun u => ρ (u, level ℓ'.top)) (fderiv ℝ ρ (portAt ℓ') (1, 0))
            (portAt ℓ').1 := HasFDerivAt.comp_hasDerivAt (l := ρ) _ hg hc
        exact h1.snd
      refine hd.unique ((hasDerivAt_const _ (level ℓ'.top)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds (portAt_fst_mem ℓ').1 (portAt_fst_mem ℓ').2] with u hu
      have hu' : (u, level ℓ'.top) ∈ unitSquare := ⟨Ioo_subset_Icc_self hu, hq.2⟩
      have h3 : (shear (R.g (e ℓ'.coupon)) (ρ (u, level ℓ'.top))).2 = level ℓ'.top := by
        rw [(key _ hu').2.2]
        have hlev : ∀ (t : Bool) (q : unitSquare), (q : ℝ × ℝ).2 = level t →
            (σ q : ℝ × ℝ).2 = level t := fun t q hq => by
          cases t
          exacts [(hb q).1.2 hq, (hb q).2.2 hq]
        exact hlev _ _ rfl
      exact h3
    -- both sides have one derivative on the square
    have hKκ : fderiv ℝ K' (portAt ℓ') = fderiv ℝ (fun q => K' (κ q)) (portAt ℓ') :=
      fderiv_eq_of_eqOn_unitSquare (hKs'.differentiable (by simp))
        ((hKs'.comp hκ).differentiable (by simp)) (fun q hq => by simp only [Function.comp_apply, hκid hq, id]) hq
    have hcomp : fderiv ℝ (fun q => θ (K' (κ q))) (portAt ℓ') =
        fderiv ℝ (fun q => K (ρ q)) (portAt ℓ') :=
      fderiv_eq_of_eqOn_unitSquare
        (((h.contDiffOn.comp_contDiff (hKs'.comp hκ) hκV)).differentiable (by simp))
        ((hKs.comp hρ).differentiable (by simp))
        (fun q hq => by simp only [Function.comp_apply, hκid hq, id]; exact (key q hq).2.1) hq
    have e1 : fderiv ℝ (fun q => θ (K' (κ q))) (portAt ℓ') (1, 0) =
        fderiv ℝ θ (K' (κ (portAt ℓ'))) (fderiv ℝ K' (portAt ℓ') (1, 0)) := by
      rw [hKκ]
      exact DFunLike.congr_fun (fderiv_comp (g := θ) (f := fun q => K' (κ q)) (portAt ℓ')
        (h.differentiableAt (hκV _)) ((hKs'.comp hκ).differentiable (by simp) _)) _
    have e2 : fderiv ℝ (fun q => K (ρ q)) (portAt ℓ') (1, 0) =
        fderiv ℝ K (ρ (portAt ℓ')) (fderiv ℝ ρ (portAt ℓ') (1, 0)) :=
      DFunLike.congr_fun (fderiv_comp (g := K) (f := ρ) (portAt ℓ')
        (hKs.differentiable (by simp) _) (hρ.differentiable (by simp) _)) _
    have hpt : K' (κ (portAt ℓ')) =
        D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2) := by
      rw [hκid hq]
      show D'.plaque ℓ'.coupon (shear (R'.g ℓ'.coupon) (portAt ℓ')) = _
      rw [R'.isSquareShear.shear_port, D'.strand_legEnd]
    rw [hcomp, e2, hfix, hpt] at e1
    rw [← e1, show fderiv ℝ ρ (portAt ℓ') (1, 0) =
      (fderiv ℝ ρ (portAt ℓ') (1, 0)).1 • ((1 : ℝ), (0 : ℝ)) from Prod.ext (by simp) (by simp [h20]),
      map_smul]
    simp

/-- At a leg the two side vectors differ by a positive factor. -/
theorem exists_smul_side (ℓ' : D'.graph.Leg) {r : Fin D.graph.ribbons} {s : ℝ}
    (hs : D.IsParam r s)
    (he : D.strand r s = θ (D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2))) :
    ∃ a > (0 : ℝ), R.side r s = a • fderiv ℝ θ
      (D'.strand (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2))
      (R'.side (D'.graph.legEnd ℓ').1 (level (D'.graph.legEnd ℓ').2)) := by
  have hIcc : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  obtain ⟨ρ, -, -, -, -, hleg⟩ := h.exists_reparam R' R ℓ'.coupon
  obtain ⟨-, μ, hμ⟩ := hleg ℓ' rfl
  obtain ⟨ℓ, hc, ht, hi, hlen, hθ⟩ := h.exists_leg ℓ'
  have hport : portAt ℓ = portAt ℓ' := by
    unfold portAt
    rw [hi, hlen, ht]
  obtain ⟨hpos, -⟩ := h.det3_pushed_side R' (Or.inr (hIcc _)) hs he
  obtain ⟨rfl, hf⟩ := D.eq_apply_of_strand_eq (r' := (D.graph.legEnd ℓ).1)
    (t := level (D.graph.legEnd ℓ).2) hs (Or.inr (hIcc _))
    (by rw [he, D.strand_legEnd, hθ, D'.strand_legEnd])
  obtain ⟨γ, hγ, hside⟩ := R.side_leg ℓ
  obtain ⟨γ', hγ', hside'⟩ := R'.side_leg ℓ'
  rw [← hf (R.side (D.graph.legEnd ℓ).1) fun hr => R.side_periodic _ hr, baseSide, smul_smul, hc, hport] at hside
  rw [hside', baseSide, smul_smul, map_smul, hμ, smul_smul] at hpos ⊢
  set w := fderiv ℝ (fun q => D.plaque (e ℓ'.coupon) (shear (R.g (e ℓ'.coupon)) q))
    (portAt ℓ') (1, 0)
  set x := γ' * -legSign D'.graph ℓ' * μ
  set y := γ * -legSign D.graph ℓ
  have hp1 := R.side_pos (D.graph.legEnd ℓ).1 _ (hIcc (D.graph.legEnd ℓ).2)
  rw [← hf (R.side (D.graph.legEnd ℓ).1) fun hr => R.side_periodic _ hr,
    ← hf (D.dirVel (D.graph.legEnd ℓ).1) fun hr => D.periodic_dirVel hr,
    ← hf (D.framing (D.graph.legEnd ℓ).1) fun hr => (D.annular_periodic _ hr).2, hside] at hp1
  have hmid : ∀ z : ℝ, det3 (D.dirVel (D.graph.legEnd ℓ).1 s) (z • w)
      (D.framing (D.graph.legEnd ℓ).1 s) = z * det3 (D.dirVel (D.graph.legEnd ℓ).1 s) w
      (D.framing (D.graph.legEnd ℓ).1 s) := fun z => by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [hmid] at hpos hp1
  have hx : x ≠ 0 := fun hx => by simp [hx] at hpos
  refine ⟨y / x, ?_, by rw [hside, smul_smul, div_mul_cancel₀ _ hx]⟩
  set d := det3 (D.dirVel (D.graph.legEnd ℓ).1 s) w (D.framing (D.graph.legEnd ℓ).1 s)
  have hd : d ≠ 0 := fun hd => by simp [hd] at hp1
  rw [show y / x = (y * d) / (x * d) from (mul_div_mul_right y x hd).symm]
  exact div_pos hp1 hpos

end IsMoved

end Diagram

end RibbonGraphB

end
