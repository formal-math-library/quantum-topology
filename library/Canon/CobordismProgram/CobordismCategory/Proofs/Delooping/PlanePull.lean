import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Height
import Canon.CobordismProgram.Submanifolds.Proofs.Pullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Pulling back slab members along maps of a plane

Members between two heights are pulled back along maps of the plane of one of the first
coordinates and the height, given by a smooth family `F` which is a local diffeomorphism on an
open set `V` and does not meet the slab at the boundary of it.  The result lies between two other
heights and is confined.  Moves of a slab, its bend into a horseshoe and the straightening of its
legs
are of this form.

## Main definitions

* `CobordismProgram.Delooping.IsPlaneChange`: such families of maps of the plane.
* `CobordismProgram.Delooping.planeMember`: the pulled back member.

## Main results

* `CobordismProgram.Delooping.isMember_planeMember`: slab families go to slab families.
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace CobordismProgram.Delooping

/-- A smooth family of maps of the plane, locally diffeomorphic on `V`, which on the boundary of
`V` avoids the band between the heights `a` and `b` and in `V` takes it from between `a'` and
`b'`. -/
structure IsPlaneChange (V : Set ((ℝ × ℝ) × ℝ)) (F : (ℝ × ℝ) × ℝ → ℝ × ℝ) (a b a' b' : ℝ) :
    Prop where
  isOpen : IsOpen V
  contDiff : ContDiff ℝ ∞ F
  injective : ∀ q ∈ V, Function.Injective (fderiv ℝ (fun z => F (z, q.2)) q.1)
  out : ∀ q ∈ closure V, q ∉ V → (F q).2 ∉ Ioo a b
  slot : ∀ q ∈ V, (F q).2 ∈ Ioo a b → q.1.2 ∈ Ioo a' b'

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {x i : Fin N}
  {V : Set ((ℝ × ℝ) × ℝ)} {F : (ℝ × ℝ) × ℝ → ℝ × ℝ} {a b a' b' : ℝ}

variable (x i) in
/-- The plane coordinates and the time. -/
def planePoint (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) : (ℝ × ℝ) × ℝ := ((e x, e i), t)

variable (x i F) in
/-- The map of the ambient space given by a map of the plane. -/
def changePlane (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  e + ((F (planePoint x i t e)).1 - e x) • EuclideanSpace.single x (1 : ℝ) +
    ((F (planePoint x i t e)).2 - e i) • EuclideanSpace.single i (1 : ℝ)

variable (x i V F) in
/-- The member pulled back along the map of the plane at time `t`. -/
def planeMember (t : ℝ) : Member D → Member D :=
  pullMember {e | planePoint x i t e ∈ V} (changePlane x i F t)

/-- The points of a member pulled back along a change of plane. -/
theorem mem_carrier_planeMember {t : ℝ} {μ : Member D} {e : EuclideanSpace ℝ (Fin N)} :
    e ∈ carrier (planeMember x i V F t μ) ↔
      planePoint x i t e ∈ V ∧ changePlane x i F t e ∈ carrier μ := by
  rw [planeMember, carrier_pullMember]
  rfl

/-- The height after a change of plane. -/
theorem changePlane_height (hxi : x ≠ i) (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    changePlane x i F t e i = (F (planePoint x i t e)).2 := by
  simp [changePlane, Ne.symm hxi]

/-- A change of plane keeps the other coordinates. -/
theorem changePlane_of_ne {j : Fin N} (hx : j ≠ x) (hi : j ≠ i) (t : ℝ)
    (e : EuclideanSpace ℝ (Fin N)) : changePlane x i F t e j = e j := by
  simp [changePlane, hx, hi]

/-- The first plane coordinate after a change of plane. -/
theorem changePlane_fst (hxi : x ≠ i) (t : ℝ) (e : EuclideanSpace ℝ (Fin N)) :
    changePlane x i F t e x = (F (planePoint x i t e)).1 := by
  simp [changePlane, hxi]

/-- A change of plane has bijective derivative on its domain. -/
theorem IsPlaneChange.bijective_fderiv (h : IsPlaneChange V F a b a' b') (hxi : x ≠ i) {t : ℝ}
    {e : EuclideanSpace ℝ (Fin N)} (he : planePoint x i t e ∈ V) :
    Function.Bijective (fderiv ℝ (changePlane x i F t) e) := by
  let π : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj x).prod (EuclideanSpace.proj i)
  let G : ℝ × ℝ → ℝ × ℝ := fun z => F (z, t)
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ G (e x, e i)
  have hG : HasFDerivAt (fun e' : EuclideanSpace ℝ (Fin N) => F (planePoint x i t e'))
      (A.comp π) e := by
    have hd : DifferentiableAt ℝ G (π e) :=
      ((h.contDiff.differentiable (by simp)) _).comp (π e) (by fun_prop)
    exact hd.hasFDerivAt.comp e π.hasFDerivAt
  have hD : HasFDerivAt (changePlane x i F t)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (A.comp π) - EuclideanSpace.proj x).smulRight
          (EuclideanSpace.single x (1 : ℝ)) +
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (A.comp π) - EuclideanSpace.proj i).smulRight
          (EuclideanSpace.single i (1 : ℝ))) e :=
    ((hasFDerivAt_id e).add (((hasFDerivAt_fst.comp e hG).sub
      (EuclideanSpace.proj x : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt).smul_const _)).add
        (((hasFDerivAt_snd.comp e hG).sub
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt).smul_const _)
  rw [hD.fderiv]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (A.comp π) - EuclideanSpace.proj x).smulRight
        (EuclideanSpace.single x (1 : ℝ)) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (A.comp π) - EuclideanSpace.proj i).smulRight
        (EuclideanSpace.single i (1 : ℝ))
  change Function.Bijective L
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    change v + ((A (v x, v i)).1 - v x) • EuclideanSpace.single x (1 : ℝ) +
      ((A (v x, v i)).2 - v i) • EuclideanSpace.single i (1 : ℝ) = 0 at hv
    have hA : A (v x, v i) = 0 := Prod.ext
      (by simpa [hxi] using congrArg (fun z : EuclideanSpace ℝ (Fin N) => z x) hv)
      (by simpa [Ne.symm hxi] using congrArg (fun z : EuclideanSpace ℝ (Fin N) => z i) hv)
    have hv2 : (v x, v i) = (0 : ℝ × ℝ) := h.injective _ he (by rw [map_zero]; exact hA)
    rw [hA, show v x = 0 from (Prod.ext_iff.1 hv2).1, show v i = 0 from
        (Prod.ext_iff.1 hv2).2] at hv
    simpa using hv
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {d : ℕ} {v : P → Member D}
  {f : P' → P} {τ : P' → ℝ}

/-- Slab families pulled back along plane maps are slab families. -/
theorem isMember_planeMember (h : IsPlaneChange V F a b a' b') (hx : (x : ℕ) < i)
    (hv : (slotClass D i d a b).IsMember v) (hf : Continuous f) (hτ : Continuous τ) :
    (slotClass D i d a' b').IsMember fun s => planeMember x i V F (τ s) (v (f s)) := by
  have hxi : x ≠ i := fun hh => hx.ne (congrArg Fin.val hh)
  have hp : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin N) × ℝ => planePoint x i q.2 q.1 :=
    ((((EuclideanSpace.proj x : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff).comp
      contDiff_fst).prodMk
      (((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff).comp
        contDiff_fst)).prodMk
        contDiff_snd
  let Gf : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) := fun q =>
    changePlane x i F q.2 q.1
  let g : EuclideanSpace ℝ (Fin N) × P' → EuclideanSpace ℝ (Fin N) := fun q => Gf (q.1, τ q.2)
  let W : Set (EuclideanSpace ℝ (Fin N) × P') := {q | planePoint x i (τ q.2) q.1 ∈ V}
  have hG : ContDiff ℝ ∞ Gf := by
    refine (contDiff_fst.add ((ContDiff.sub (contDiff_fst.comp (h.contDiff.comp hp)) ?_).smul
      contDiff_const)).add ((ContDiff.sub (contDiff_snd.comp (h.contDiff.comp hp)) ?_).smul
        contDiff_const)
    exacts [(EuclideanSpace.proj x : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp contDiff_fst,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).contDiff.comp contDiff_fst]
  have hg : IsSmoothAlongFibres g W :=
    IsSmoothAlongFibres.of_contDiff_param (g := Gf) (φ := τ) hG hτ W
  have hgc : Continuous g :=
    hG.continuous.comp (continuous_fst.prodMk (hτ.comp continuous_snd))
  have hW : IsOpen W := h.isOpen.preimage
    (hp.continuous.comp (continuous_fst.prodMk (hτ.comp continuous_snd)))
  have hslot : ∀ s e, planePoint x i (τ s) e ∈ V → changePlane x i F (τ s) e ∈ carrier (v (f s)) →
      a' < e i ∧ e i < b' := fun s e he hc => by
    refine h.slot _ he ?_
    rw [← changePlane_height hxi]
    exact hv.2 _ _ hc
  refine ⟨⟨IsFamily.of_isFamilyOn (fun _ => subset_univ _) fun e _ s => ?_, fun s₀ R => ?_⟩,
    fun s e he => hslot s e (mem_carrier_planeMember.1 he).1 (mem_carrier_planeMember.1 he).2⟩
  · by_cases he : planePoint x i (τ s) e ∈ V
    · refine ⟨W, hW, he, ?_⟩
      have hb : ∀ q ∈ W, Function.Bijective (fibreDeriv g q) := fun q hq => by
        unfold fibreDeriv
        exact h.bijective_fderiv hxi (t := τ q.2) (e := q.1) hq
      have hval : ∀ q ∈ W,
          planeMember x i V F (τ q.2) (v (f q.2)) q.1 = pullValue g f v q := fun q hq => by
        rw [planeMember, pullMember, if_pos (show q.1 ∈ {e | planePoint x i (τ q.2) e ∈ V} from hq)]
        rfl
      exact (hv.1.1.isFamilyOn (W := univ) isOpen_univ (by simp)).pullback
        isOpen_univ hW hf hg hb (fun _ _ => trivial) hval
    -- near a point outside `V` there is no member
    by_cases hcl : planePoint x i (τ s) e ∈ closure V
    swap
    · let O : Set (EuclideanSpace ℝ (Fin N) × P') :=
        (fun q => planePoint x i (τ q.2) q.1) ⁻¹' (closure V)ᶜ
      have hO : IsOpen O := isClosed_closure.isOpen_compl.preimage
        (hp.continuous.comp (continuous_fst.prodMk (hτ.comp continuous_snd)))
      refine ⟨O, hO, hcl, ((IsFamily.empty (P := P') (U := univ)).isFamilyOn (W := univ) isOpen_univ
        (by simp)).congr hO (subset_univ _) fun q hq => eq_none_of_notMem fun hq' => ?_⟩
      exact hq (subset_closure (mem_carrier_planeMember.1 hq').1)
    · let O : Set (EuclideanSpace ℝ (Fin N) × P') :=
        ((fun q => (g q, f q.2)) ⁻¹' closure (familyGraph v))ᶜ
      have hO : IsOpen O :=
        (isClosed_closure.preimage (hgc.prodMk (hf.comp continuous_snd))).isOpen_compl
      have heO : (e, s) ∈ O := fun hm => by
        have := hv.2 _ _ (hv.1.1.isClosed _ hm trivial)
        rw [changePlane_height hxi] at this
        exact h.out _ hcl he this
      refine ⟨O, hO, heO, ((IsFamily.empty (P := P') (U := univ)).isFamilyOn (W := univ) isOpen_univ
        (by simp)).congr hO (subset_univ _) fun q hq => eq_none_of_notMem fun hq' => ?_⟩
      exact hq (subset_closure (mem_carrier_planeMember.1 hq').2)
  · let K : Set ((ℝ × ℝ) × ℝ) := (Icc (-|R|) |R| ×ˢ Icc a' b') ×ˢ Icc (τ s₀ - 1) (τ s₀ + 1)
    obtain ⟨C₁, hC₁⟩ := ((isCompact_Icc.prod isCompact_Icc).prod
      isCompact_Icc).exists_bound_of_continuousOn (h.contDiff.continuous.continuousOn (s := K))
    obtain ⟨C, hC⟩ := hv.1.2 (f s₀) (max R C₁)
    refine ⟨max C (max |a'| |b'|), ?_⟩
    filter_upwards [hf.continuousAt.eventually hC,
      hτ.continuousAt.eventually (Icc_mem_nhds (sub_one_lt _) (lt_add_one _))]
      with s hs hts e he hR j hj
    obtain ⟨heV, hec⟩ := mem_carrier_planeMember.1 he
    have hei := hslot s e heV hec
    rcases eq_or_ne j i with rfl | hji
    · exact (abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a').trans hei.1.le),
        (hei.2.le.trans (le_abs_self b')).trans (le_max_right _ _)⟩).trans (le_max_right C _)
    have hjx : j ≠ x := fun hh => (hj.trans_eq (congrArg Fin.val hh)).not_gt hx
    refine (changePlane_of_ne (F := F) hjx hji (τ s) e ▸ hs _ hec (fun l hl => ?_) j hj).trans
      (le_max_left _ _)
    rcases eq_or_ne l x with rfl | hlx
    · rw [changePlane_fst hxi]
      refine le_trans ?_ (le_max_right _ _)
      have hmem : planePoint l i (τ s) e ∈ K :=
        ⟨⟨abs_le.1 ((hR l hl).trans (le_abs_self R)), hei.1.le, hei.2.le⟩, hts⟩
      exact (norm_fst_le _).trans (hC₁ _ hmem)
    · rw [changePlane_of_ne hlx fun hh => hl.ne (congrArg Fin.val hh)]
      exact (hR l hl).trans (le_max_left _ _)

end CobordismProgram.Delooping
