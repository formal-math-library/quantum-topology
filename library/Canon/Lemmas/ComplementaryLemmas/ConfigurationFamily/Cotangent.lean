/-
The cotangent lines at a marked point in a family of pointed Riemann surfaces.
-/
import Canon.Lemmas.ComplementaryLemmas.ConfigurationFamily.Fibre
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The cotangent lines at a marked point

The cotangent lines `T*_{x_i} Σ` at the `i`-th marked point of the pointed Riemann surfaces `Σ` form
a holomorphic line bundle on the moduli space of these surfaces: in a holomorphic family the
holomorphic sections are the differentials at `x_i`, along the surfaces, of the holomorphic
functions on the union of the surfaces.

* `cotangentLine`: the cotangent line at a marked point.
* `IsHolomorphicAt`: the sections of the cotangent lines in a family that are holomorphic near a
  parameter.
* `coframe`: the differential of the first entry of a fibred chart.
* `isHolomorphicAt_smul_coframe_iff`: this is a holomorphic frame.
* `IsHolomorphicAt.pullback`: maps of families pull back holomorphic sections to holomorphic ones.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.ConfigurationFamily

open CFT SubmersionFibre

variable {g n k : ℕ}

/-- The cotangent line of a pointed Riemann surface at a marked point. -/
abbrev cotangentLine (S : PointedRiemannSurface g n) (i : Fin n) : Type :=
  TangentSpace 𝓘(ℂ) (S.mark i) →L[ℂ] ℂ

variable (f : ConfigurationFamily g n k) (i : Fin n)

/-- The differential at a marked point, along the surface over a parameter, of a function on the
union of the surfaces. -/
def differential (φ : f.total → ℂ) (b : f.base) : cotangentLine (fibre f b) i :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ incl f b) ((fibre f b).mark i)

/-- A section of the cotangent lines at a marked point is holomorphic near a parameter if it is
there the differential along the surfaces of a holomorphic function. -/
def IsHolomorphicAt (s : ∀ b, cotangentLine (fibre f b) i) (b₀ : f.base) : Prop :=
  ∃ φ : f.total → ℂ,
    (∀ᶠ x in 𝓝 (f.point i b₀), MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ x) ∧
      ∀ᶠ b in 𝓝 b₀, s b = differential f i φ b

variable {f}

/-- The coordinate that a fibred chart gives on the surface over a parameter. -/
def coordinate {Φ : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ))}
    (hΦ : IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ) (b : f.base) :
    OpenPartialHomeomorph (fibre f b).surface.carrier ℂ :=
  slice (proj_eq_iff f b) hΦ ((fibre f b).mark i)

/-- The coordinate that a fibred chart gives is a chart of the surface. -/
theorem coordinate_mem_atlas {Φ : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ))}
    (hΦ : IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ) (b : f.base) :
    coordinate i hΦ b ∈ atlas ℂ (fibre f b).surface.carrier :=
  ⟨Φ, hΦ, _, rfl⟩

/-- The differential at a marked point of the coordinate that a fibred chart gives on the surface
over a parameter. -/
def coframe {Φ : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ))}
    (hΦ : IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ) (b : f.base) :
    cotangentLine (fibre f b) i :=
  mfderiv 𝓘(ℂ) 𝓘(ℂ) (coordinate i hΦ b) ((fibre f b).mark i)

variable {i} {Φ : OpenPartialHomeomorph f.total (ℂ × (Fin k → ℂ))}
  (hΦ : IsFibredChart (ℂ × (Fin k → ℂ)) (param f) Φ) {b : f.base}

/-- The coordinate is differentiable at the marked point. -/
theorem mdifferentiableAt_coordinate (hb : f.point i b ∈ Φ.source) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (coordinate i hΦ b) ((fibre f b).mark i) :=
  mdifferentiableAt_atlas (coordinate_mem_atlas i hΦ b) hb

/-- The differential of the coordinate does not vanish. -/
theorem coframe_ne_zero (hb : f.point i b ∈ Φ.source) : coframe i hΦ b ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := (mdifferentiable_of_mem_atlas (I := 𝓘(ℂ))
    (coordinate_mem_atlas i hΦ b)).mfderiv_surjective (x := (fibre f b).mark i) hb (1 : ℂ)
  have h2 : coframe i hΦ b v = 1 := hv
  rw [h] at h2
  exact zero_ne_one h2

/-- The differential along the surface of a function in terms of that of the coordinate. -/
theorem differential_eq (hb : f.point i b ∈ Φ.source) {φ : f.total → ℂ}
    (hφ : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ (f.point i b)) :
    differential f i φ b =
      deriv (fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) (Φ (f.point i b)).1 • coframe i hΦ b := by
  have h0 : Φ (f.point i b) = ((Φ (f.point i b)).1, (b : Fin k → ℂ)) :=
    Prod.ext rfl ((hΦ.snd_eq _ hb).trans (congrArg Subtype.val (f.proj_point i b)))
  have h1 : φ ∘ incl f b =ᶠ[𝓝 ((fibre f b).mark i)]
      (fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) ∘ coordinate i hΦ b := by
    filter_upwards [(coordinate i hΦ b).open_source.mem_nhds hb] with x hx
    have h2 := coe_slice_symm (proj_eq_iff f b) hΦ (x₀ := (fibre f b).mark i)
      ((coordinate i hΦ b).map_source hx)
    have h3 : (slice (proj_eq_iff f b) hΦ ((fibre f b).mark i)).symm (coordinate i hΦ b x) = x :=
      (coordinate i hΦ b).left_inv hx
    rw [Function.comp_apply, Function.comp_apply, ← h2, h3]
    rfl
  have h4 : DifferentiableAt ℂ (fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) (Φ (f.point i b)).1 := by
    have h5 : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, ℂ × (Fin k → ℂ)) Φ.symm
        ((Φ (f.point i b)).1, (b : Fin k → ℂ)) := by
      rw [← h0]
      exact (hΦ.mdifferentiableOn_symm _ (Φ.map_source hb)).mdifferentiableAt
        (Φ.open_target.mem_nhds (Φ.map_source hb))
    have h6 : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ
        (Φ.symm ((Φ (f.point i b)).1, (b : Fin k → ℂ))) := by
      rw [← h0, Φ.left_inv hb]
      exact hφ
    have h7 : DifferentiableAt ℂ (fun w : ℂ => (w, (b : Fin k → ℂ))) (Φ (f.point i b)).1 :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (Φ (f.point i b)).1
      (g := φ ∘ Φ.symm) (f := fun w : ℂ => (w, (b : Fin k → ℂ))) (h6.comp _ h5)
      (mdifferentiableAt_iff_differentiableAt.2 h7))
  have h7 : differential f i φ b = (mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun w => φ (Φ.symm (w, (b : Fin k → ℂ))))
      (Φ (f.point i b)).1).comp (coframe i hΦ b) :=
    h1.mfderiv_eq.trans (mfderiv_comp _ (mdifferentiableAt_iff_differentiableAt.2 h4)
      (mdifferentiableAt_coordinate hΦ hb))
  rw [h7, mfderiv_eq_fderiv]
  refine ContinuousLinearMap.ext fun v => ?_
  let c : ℂ := coframe i hΦ b v
  exact (fderiv_eq_smul_deriv (f := fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) c).trans
    (mul_comm c _)

/-- Near a parameter the marked point is in the domain of a fibred chart that contains it there. -/
theorem eventually_point_mem {U : Set f.total} (hU : U ∈ 𝓝 (f.point i b)) :
    ∀ᶠ b' in 𝓝 b, f.point i b' ∈ U :=
  (f.mdifferentiable_point i b).continuousAt.eventually hU

include hΦ in
/-- The differentials along the surfaces of a holomorphic function depend holomorphically on the
parameter, in terms of those of the coordinate. -/
theorem eventually_mdifferentiableAt_deriv (hb : f.point i b ∈ Φ.source) {φ : f.total → ℂ}
    (hφ : ∀ᶠ x in 𝓝 (f.point i b), MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ x) :
    ∀ᶠ b' in 𝓝 b, MDifferentiableAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) (fun b : f.base =>
      deriv (fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) (Φ (f.point i b)).1) b' := by
  obtain ⟨U, hUφ, hU, hbU⟩ := eventually_nhds_iff.1 (hφ.and (Φ.open_source.mem_nhds hb))
  -- the function in the chart
  set q : ℂ × (Fin k → ℂ) → ℂ := φ ∘ Φ.symm
  set W := Φ.target ∩ Φ.symm ⁻¹' U
  have hW : IsOpen W := Φ.isOpen_inter_preimage_symm hU
  have hq : DifferentiableOn ℂ q W := mdifferentiableOn_iff_differentiableOn.1
    (MDifferentiableOn.comp (u := U) (fun x hx => (hUφ x hx).1.mdifferentiableWithinAt)
      (hΦ.mdifferentiableOn_symm.mono inter_subset_left) fun _ h => h.2)
  have hq' := StableMappingClass.Moduli.differentiableOn_fderiv_apply hW hq
    ((1 : ℂ), (0 : Fin k → ℂ))
  have hmem : ∀ b' : f.base, f.point i b' ∈ U → Φ (f.point i b') ∈ W := fun b' h =>
    ⟨Φ.map_source (hUφ _ h).2, by rw [mem_preimage, Φ.left_inv (hUφ _ h).2]; exact h⟩
  have hd : ∀ b' : f.base, f.point i b' ∈ U →
      deriv (fun w => φ (Φ.symm (w, (b' : Fin k → ℂ)))) (Φ (f.point i b')).1 =
        fderiv ℂ q (Φ (f.point i b')) ((1 : ℂ), (0 : Fin k → ℂ)) := by
    intro b' h
    have h0 : Φ (f.point i b') = ((Φ (f.point i b')).1, (b' : Fin k → ℂ)) :=
      Prod.ext rfl ((hΦ.snd_eq _ (hUφ _ h).2).trans (congrArg Subtype.val (f.proj_point i b')))
    have h1 : HasDerivAt (fun w : ℂ => (w, (b' : Fin k → ℂ))) ((1 : ℂ), (0 : Fin k → ℂ))
        (Φ (f.point i b')).1 := HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
    have h2 : HasFDerivAt q (fderiv ℂ q (Φ (f.point i b')))
        ((Φ (f.point i b')).1, (b' : Fin k → ℂ)) := by
      rw [← h0]
      exact ((hq _ (hmem b' h)).differentiableAt (hW.mem_nhds (hmem b' h))).hasFDerivAt
    exact (h2.comp_hasDerivAt (Φ (f.point i b')).1 h1).deriv
  have hev := eventually_point_mem (i := i) (hU.mem_nhds hbU)
  filter_upwards [hev.eventually_nhds] with b' hb'
  refine MDifferentiableAt.congr_of_eventuallyEq (f := fun b : f.base =>
    fderiv ℂ q (Φ (f.point i b)) ((1 : ℂ), (0 : Fin k → ℂ))) ?_ (hb'.mono hd)
  have h3 := hb'.self_of_nhds
  exact MDifferentiableAt.comp b' (g := fun x => fderiv ℂ q x ((1 : ℂ), (0 : Fin k → ℂ)))
    (f := fun b : f.base => Φ (f.point i b))
    (mdifferentiableAt_iff_differentiableAt.2 ((hq' _ (hmem b' h3)).differentiableAt
      (hW.mem_nhds (hmem b' h3))))
    (((hΦ.mdifferentiableOn _ (hUφ _ h3).2).mdifferentiableAt
      (Φ.open_source.mem_nhds (hUφ _ h3).2)).comp b' (f.mdifferentiable_point i b'))

/-- **A fibred chart gives a holomorphic frame of the cotangent lines** at a marked point in its
domain: a multiple of the differential of its coordinate is a holomorphic section exactly when the
factor is a holomorphic function of the parameter. -/
theorem isHolomorphicAt_smul_coframe_iff (hb : f.point i b ∈ Φ.source) (c : f.base → ℂ) :
    IsHolomorphicAt f i (fun b => c b • coframe i hΦ b) b ↔
      ∀ᶠ b' in 𝓝 b, MDifferentiableAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) c b' := by
  constructor
  · rintro ⟨φ, hφ, hc⟩
    have h1 := eventually_mdifferentiableAt_deriv hΦ hb hφ
    have h2 : c =ᶠ[𝓝 b] fun b : f.base =>
        deriv (fun w => φ (Φ.symm (w, (b : Fin k → ℂ)))) (Φ (f.point i b)).1 := by
      filter_upwards [hc, eventually_point_mem (i := i) (Φ.open_source.mem_nhds hb),
        eventually_point_mem (i := i) hφ] with b' h3 h4 h5
      rw [differential_eq hΦ h4 h5] at h3
      exact smul_left_injective ℂ (coframe_ne_zero hΦ h4) h3
    filter_upwards [h1, h2.eventually_nhds] with b' h3 h4
    exact h3.congr_of_eventuallyEq h4
  · intro hc
    have hp : f.proj (f.point i b) = b := f.proj_point i b
    have hφ : ∀ᶠ x in 𝓝 (f.point i b), MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ)
        (fun x => c (f.proj x) * (Φ x).1) x := by
      have h1 : ∀ᶠ x in 𝓝 (f.point i b),
          MDifferentiableAt 𝓘(ℂ, Fin k → ℂ) 𝓘(ℂ) c (f.proj x) :=
        (f.mdifferentiable_proj _).continuousAt.eventually (by rw [hp]; exact hc)
      filter_upwards [h1, Φ.open_source.mem_nhds hb] with x h2 h3
      have h4 : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) (fun x => (Φ x).1) x :=
        MDifferentiableAt.comp x (g := Prod.fst)
          (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_fst)
          ((hΦ.mdifferentiableOn _ h3).mdifferentiableAt (Φ.open_source.mem_nhds h3))
      exact (h2.comp x (f.mdifferentiable_proj x)).mul h4
    refine ⟨fun x => c (f.proj x) * (Φ x).1, hφ, ?_⟩
    filter_upwards [eventually_point_mem (i := i) (Φ.open_source.mem_nhds hb),
      eventually_point_mem (i := i) hφ] with b' h1 h2
    rw [differential_eq hΦ h1 h2]
    congr 1
    have h0 : ((Φ (f.point i b')).1, (b' : Fin k → ℂ)) = Φ (f.point i b') :=
      Prod.ext rfl ((hΦ.snd_eq _ h1).trans (congrArg Subtype.val (f.proj_point i b'))).symm
    have h3 : (fun w => c (f.proj (Φ.symm (w, (b' : Fin k → ℂ)))) *
        (Φ (Φ.symm (w, (b' : Fin k → ℂ)))).1) =ᶠ[𝓝 (Φ (f.point i b')).1] fun w => c b' * w := by
      have h4 : ∀ᶠ w in 𝓝 (Φ (f.point i b')).1, (w, (b' : Fin k → ℂ)) ∈ Φ.target := by
        refine (Continuous.continuousAt (by fun_prop : Continuous fun w : ℂ =>
          (w, (b' : Fin k → ℂ)))).eventually (Φ.open_target.mem_nhds ?_)
        change ((Φ (f.point i b')).1, (b' : Fin k → ℂ)) ∈ Φ.target
        rw [h0]
        exact Φ.map_source h1
      filter_upwards [h4] with w hw
      have h5 : f.proj (Φ.symm (w, (b' : Fin k → ℂ))) = b' := Subtype.ext (by
        have := hΦ.snd_eq _ (Φ.map_target hw)
        rw [Φ.right_inv hw] at this
        exact this.symm)
      rw [h5, Φ.right_inv hw]
    rw [h3.deriv_eq, deriv_const_mul_id']

section Pullback

variable {S T R : PointedRiemannSurface g n}

/-- The pull-back of cotangent vectors at a marked point along an isomorphism of pointed Riemann
surfaces. -/
def cotangentPullback (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier)
    (i : Fin n) : cotangentLine T i →ₗ[ℂ] cotangentLine S i where
  toFun l := ContinuousLinearMap.comp (M₂ := ℂ) l (mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv (S.mark i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The pull-back of the differential of a function is the differential of the composition. -/
theorem cotangentPullback_mfderiv
    (e : RiemannSurface.Biholomorph S.surface.carrier T.surface.carrier) {i : Fin n}
    (he : e.toEquiv (S.mark i) = T.mark i) {φ : T.surface.carrier → ℂ}
    (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ (T.mark i)) :
    cotangentPullback e i (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ (T.mark i)) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.toEquiv) (S.mark i) := by
  have h1 : ∀ y, e.toEquiv (S.mark i) = y → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y → ∀ v : ℂ,
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) φ y : ℂ → ℂ)
        ((mfderiv 𝓘(ℂ) 𝓘(ℂ) e.toEquiv (S.mark i) : ℂ → ℂ) v) =
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) (φ ∘ e.toEquiv) (S.mark i) : ℂ → ℂ) v := by
    rintro _ rfl hφ v
    rw [mfderiv_comp _ hφ (e.mdifferentiable_toFun _)]
    rfl
  exact ContinuousLinearMap.ext fun v => h1 _ he hφ v

variable {m : ℕ} {f' : ConfigurationFamily g n m}

/-- The pull-back along an isomorphism of two surfaces of the differential of a function on the
second family is the differential of its composition with a map of the families that gives the
isomorphism. -/
theorem cotangentPullback_differential {b' : f'.base} {F : f'.total → f.total}
    (e : RiemannSurface.Biholomorph (fibre f' b').surface.carrier (fibre f b).surface.carrier)
    (he : e.toEquiv ((fibre f' b').mark i) = (fibre f b).mark i)
    (heF : ∀ x, incl f b (e.toEquiv x) = F (incl f' b' x)) {φ : f.total → ℂ}
    (hφ : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ (f.point i b)) :
    cotangentPullback e i (differential f i φ b) = differential f' i (φ ∘ F) b' := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (φ ∘ incl f b) ((fibre f b).mark i) :=
    MDifferentiableAt.comp _ hφ (mdifferentiable_incl f b _)
  refine (cotangentPullback_mfderiv e he h1).trans ?_
  have h2 : (φ ∘ incl f b) ∘ e.toEquiv = (φ ∘ F) ∘ incl f' b' :=
    funext fun x => congrArg φ (heF x)
  rw [h2]
  rfl

/-- **Pull-backs of holomorphic sections of the cotangent lines are holomorphic**: if a holomorphic
map of the unions of the surfaces of two families is given on the surfaces by isomorphisms of
pointed Riemann surfaces, it pulls back holomorphic sections to holomorphic sections. -/
theorem IsHolomorphicAt.pullback {h : f'.base → f.base} {F : f'.total → f.total}
    (hF : MDifferentiable 𝓘(ℂ, ℂ × (Fin m → ℂ)) 𝓘(ℂ, ℂ × (Fin k → ℂ)) F)
    (e : ∀ b, RiemannSurface.Biholomorph (fibre f' b).surface.carrier
      (fibre f (h b)).surface.carrier)
    (he : ∀ b j, (e b).toEquiv ((fibre f' b).mark j) = (fibre f (h b)).mark j)
    (heF : ∀ b x, incl f (h b) ((e b).toEquiv x) = F (incl f' b x))
    {s : ∀ b, cotangentLine (fibre f b) i} {b₀ : f'.base} (hh : ContinuousAt h b₀)
    (hs : IsHolomorphicAt f i s (h b₀)) :
    IsHolomorphicAt f' i (fun b => cotangentPullback (e b) i (s (h b))) b₀ := by
  obtain ⟨φ, hφ, hsφ⟩ := hs
  have hpt : ∀ b, F (f'.point i b) = f.point i (h b) := fun b => by
    have h1 := heF b ((fibre f' b).mark i)
    rw [he, incl_mark, incl_mark] at h1
    exact h1.symm
  refine ⟨φ ∘ F, ?_, ?_⟩
  · have h1 : ∀ᶠ x in 𝓝 (f'.point i b₀),
        MDifferentiableAt 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ) φ (F x) :=
      (hF _).continuousAt.eventually (by rw [hpt]; exact hφ)
    exact h1.mono fun x hx => hx.comp x (hF x)
  · filter_upwards [hh.eventually hsφ, hh.eventually (eventually_point_mem (i := i) hφ)]
      with b h1 h2
    rw [h1]
    exact cotangentPullback_differential (e b) (he b i) (heF b) h2

end Pullback

end ComplementaryLemmas.ConfigurationFamily
