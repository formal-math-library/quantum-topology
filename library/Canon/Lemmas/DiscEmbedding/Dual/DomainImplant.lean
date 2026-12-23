/-
Changing a map on a piece of its domain through a lift along a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Implants in the domain

Let `f : X → M` be lifted on an open piece `U` of its domain along a local diffeomorphism `q`
defined on an open set `N` of a vector space. A family of maps of `N` which fix the lifted points
outside a closed set `K ⊆ U` changes `f` on that piece alone. When the members are local
diffeomorphisms the change is a regular homotopy: the new maps are immersions when `f` is one.
The map `q` need not be injective, so this includes moves of a sheet along an immersed disc.

## Main definitions and results

* `DiscEmbedding.domainImplant f q U ι h`: the changed map.
* `DiscEmbedding.IsLiftOn q N f U ι`: `ι` lifts `f` along `q` on the open set `U`.
* `DiscEmbedding.IsLiftOn.contMDiffWithinAt_domainImplant`: smoothness of the changed family.
* `DiscEmbedding.IsLiftOn.injective_mfderivWithin_domainImplant`: immersions stay immersions.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {X M E : Type*}

open Classical in
/-- The map which is `f` outside `U` and reads on `U` as the map `h` through the lift `ι`. -/
def domainImplant (f : X → M) (q : E → M) (U : Set X) (ι : X → E) (h : E → E) (x : X) : M :=
  if x ∈ U then q (h (ι x)) else f x

variable {f : X → M} {q : E → M} {N : Set E} {U : Set X} {ι : X → E}

/-- On the piece the implant reads through the lift. -/
theorem domainImplant_of_mem (h : E → E) {x : X} (hx : x ∈ U) :
    domainImplant f q U ι h x = q (h (ι x)) :=
  if_pos hx

/-- Off the piece the implant is the given map. -/
theorem domainImplant_of_notMem (h : E → E) {x : X} (hx : x ∉ U) :
    domainImplant f q U ι h x = f x :=
  if_neg hx

variable [TopologicalSpace X] [TopologicalSpace E]

/-- The map `ι` lifts `f` along `q` on the open set `U`, continuously and into `N`. -/
structure IsLiftOn (q : E → M) (N : Set E) (f : X → M) (U : Set X) (ι : X → E) : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen U
  /-- The lift is continuous. -/
  continuousOn : ContinuousOn ι U
  /-- The lift stays in `N`. -/
  mapsTo : MapsTo ι U N
  /-- It is a lift. -/
  apply_eq : ∀ x ∈ U, q (ι x) = f x

variable {K : Set X}

/-- A map fixing the lifted points outside `K` changes `f` only on `K`. -/
theorem IsLiftOn.domainImplant_eq (hι : IsLiftOn q N f U ι) {h : E → E}
    (hh : ∀ x ∈ U, x ∉ K → h (ι x) = ι x) {x : X} (hx : x ∉ K) :
    domainImplant f q U ι h x = f x := by
  by_cases hxU : x ∈ U
  · rw [domainImplant_of_mem h hxU, hh x hxU hx, hι.apply_eq x hxU]
  · exact domainImplant_of_notMem h hxU

/-- The restriction of a lift to a smaller open piece is a lift. -/
theorem IsLiftOn.mono (hι : IsLiftOn q N f U ι) {U' : Set X} (hU' : IsOpen U') (hsub : U' ⊆ U) :
    IsLiftOn q N f U' ι :=
  ⟨hU', hι.continuousOn.mono hsub, hι.mapsTo.mono_left hsub, fun x hx => hι.apply_eq x (hsub hx)⟩

end DiscEmbedding

namespace DiscEmbedding

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*} [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X] [ChartedSpace HX X]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : X → M} {q : E → M} {N : Set E} {U K s : Set X} {ι : X → E}

/-- A lift of a map along a local diffeomorphism is as smooth as the map. -/
theorem IsLiftOn.contMDiffWithinAt (hι : IsLiftOn q N f U ι)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) {x : X} (hx : x ∈ U)
    (hf : ContMDiffWithinAt J I ∞ f s x) : ContMDiffWithinAt J 𝓘(ℝ, E) ∞ ι s x := by
  have hd := hq (ι x) (hι.mapsTo hx)
  have hfx : f x = q (ι x) := (hι.apply_eq x hx).symm
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ hd.localInverse (f x) :=
    hfx ▸ hd.localInverse_contMDiffAt
  have hnear : ∀ᶠ y in 𝓝 x, hd.localInverse (f y) = ι y := by
    filter_upwards [hι.isOpen.mem_nhds hx,
      (hι.continuousOn.continuousAt (hι.isOpen.mem_nhds hx)).preimage_mem_nhds
        (hd.localInverse.open_target.mem_nhds hd.localInverse_mem_target)] with y hy hy'
    rw [← hι.apply_eq y hy]
    exact hd.localInverse_left_inv hy'
  exact (h1.comp_contMDiffWithinAt x hf).congr_of_eventuallyEq
    ((eventually_nhdsWithin_of_eventually_nhds hnear).mono fun _ h => h.symm) hnear.self_of_nhds.symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family of maps preserving `N` and fixing the lifted points outside the closed
`K ⊆ U` gives a family which is smooth in the parameter and the point together. -/
theorem IsLiftOn.contMDiffWithinAt_domainImplant (hι : IsLiftOn q N f U ι)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) (hK : IsClosed K) (hKU : K ⊆ U)
    {h : V × E → E} (hh : ContDiff ℝ ∞ h) (hmaps : ∀ v, ∀ z ∈ N, h (v, z) ∈ N)
    (hfix : ∀ v, ∀ x ∈ U, x ∉ K → h (v, ι x) = ι x) {p : V × X}
    (hf : ContMDiffWithinAt J I ∞ f s p.2) :
    ContMDiffWithinAt (𝓘(ℝ, V).prod J) I ∞
      (fun r : V × X => domainImplant f q U ι (fun z => h (r.1, z)) r.2) (univ ×ˢ s) p := by
  have hsnd : MapsTo (Prod.snd : V × X → X) (univ ×ˢ s) s := fun r hr => hr.2
  by_cases hp : p.2 ∈ U
  · have h1 : ContMDiffWithinAt (𝓘(ℝ, V).prod J) 𝓘(ℝ, E) ∞ (fun r : V × X => ι r.2)
        (univ ×ˢ s) p :=
      (hι.contMDiffWithinAt hq hp hf).comp p contMDiffWithinAt_snd hsnd
    have h2 : ContMDiffWithinAt (𝓘(ℝ, V).prod J) 𝓘(ℝ, V × E) ∞
        (fun r : V × X => (r.1, ι r.2)) (univ ×ˢ s) p :=
      contMDiffWithinAt_fst.prodMk_space h1
    have h3 : ContMDiffWithinAt (𝓘(ℝ, V).prod J) I ∞
        (fun r : V × X => q (h (r.1, ι r.2))) (univ ×ˢ s) p :=
      (hq _ (hmaps p.1 _ (hι.mapsTo hp))).contMDiffAt.comp_contMDiffWithinAt p
        (hh.contMDiff.contMDiffAt.comp_contMDiffWithinAt p h2)
    refine h3.congr_of_eventuallyEq ?_ (domainImplant_of_mem _ hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((continuous_snd (X := V)).continuousAt.preimage_mem_nhds (hι.isOpen.mem_nhds hp))] with r hr
    exact domainImplant_of_mem _ hr
  · have hp' : p.2 ∉ K := fun h' => hp (hKU h')
    refine (hf.comp p contMDiffWithinAt_snd hsnd).congr_of_eventuallyEq ?_
      (hι.domainImplant_eq (hfix p.1) hp')
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((continuous_snd (X := V)).continuousAt.preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds hp'))] with r hr
    exact hι.domainImplant_eq (hfix r.1) hr

/-- One smooth map preserving `N` and fixing the lifted points outside `K` gives a smooth map. -/
theorem IsLiftOn.contMDiffWithinAt_domainImplant_const (hι : IsLiftOn q N f U ι)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) (hK : IsClosed K) (hKU : K ⊆ U)
    {h : E → E} (hh : ContDiff ℝ ∞ h) (hmaps : MapsTo h N N)
    (hfix : ∀ x ∈ U, x ∉ K → h (ι x) = ι x) {x : X} (hf : ContMDiffWithinAt J I ∞ f s x) :
    ContMDiffWithinAt J I ∞ (domainImplant f q U ι h) s x := by
  have hfam := hι.contMDiffWithinAt_domainImplant (V := ℝ) (s := s) hq hK hKU
    (h := fun r : ℝ × E => h r.2) (hh.comp contDiff_snd) (fun _ z hz => hmaps hz)
    (fun _ y hy hy' => hfix y hy hy') (p := ((0 : ℝ), x)) hf
  exact hfam.comp x ((contMDiffWithinAt_const (c := (0 : ℝ))).prodMk contMDiffWithinAt_id)
    fun y hy => ⟨mem_univ _, hy⟩

/-- An implant of a map with injective differential keeps immersions immersions. -/
theorem IsLiftOn.injective_mfderivWithin_domainImplant (hι : IsLiftOn q N f U ι)
    (hq : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ q z) (hK : IsClosed K) (hKU : K ⊆ U)
    {h : E → E} (hh : ContDiff ℝ ∞ h) (hmaps : MapsTo h N N)
    (hfix : ∀ x ∈ U, x ∉ K → h (ι x) = ι x) (hinj : ∀ z, Injective (fderiv ℝ h z)) {x : X}
    (hs : UniqueMDiffWithinAt J s x) (hf : ContMDiffWithinAt J I ∞ f s x)
    (hfinj : Injective (mfderivWithin J I f s x)) :
    Injective (mfderivWithin J I (domainImplant f q U ι h) s x) := by
  by_cases hx : x ∈ U
  · have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hι' : MDifferentiableWithinAt J 𝓘(ℝ, E) ι s x :=
      (hι.contMDiffWithinAt hq hx hf).mdifferentiableWithinAt hne
    have hqd : ∀ z ∈ N, MDifferentiableAt 𝓘(ℝ, E) I q z := fun z hz =>
      (hq z hz).contMDiffAt.mdifferentiableAt hne
    have hqi : ∀ z (hz : z ∈ N), Injective (mfderiv 𝓘(ℝ, E) I q z) := fun z hz => by
      rw [← (hq z hz).mfderivToContinuousLinearEquiv_coe hne]
      exact ContinuousLinearEquiv.injective _
    have hhd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) h (ι x) :=
      hh.contMDiff.contMDiffAt.mdifferentiableAt hne
    have heq : f =ᶠ[𝓝[s] x] q ∘ ι :=
      (eventually_nhdsWithin_of_eventually_nhds (hι.isOpen.mem_nhds hx)).mono
        fun y hy => (hι.apply_eq y hy).symm
    have heq' : domainImplant f q U ι h =ᶠ[𝓝[s] x] q ∘ (h ∘ ι) :=
      (eventually_nhdsWithin_of_eventually_nhds (hι.isOpen.mem_nhds hx)).mono
        fun y hy => domainImplant_of_mem h hy
    rw [heq'.mfderivWithin_eq (domainImplant_of_mem h hx),
      mfderiv_comp_mfderivWithin x (hqd _ (hmaps (hι.mapsTo hx)))
        (hhd.comp_mdifferentiableWithinAt x hι') hs,
      mfderiv_comp_mfderivWithin x hhd hι' hs]
    rw [heq.mfderivWithin_eq (hι.apply_eq x hx).symm,
      mfderiv_comp_mfderivWithin x (hqd _ (hι.mapsTo hx)) hι' hs] at hfinj
    have hι'' : Injective (mfderivWithin J 𝓘(ℝ, E) ι s x) :=
      Injective.of_comp (f := mfderiv 𝓘(ℝ, E) I q (ι x)) hfinj
    have hh' : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) h (ι x)) := by
      rw [mfderiv_eq_fderiv]
      exact hinj (ι x)
    exact (hqi _ (hmaps (hι.mapsTo hx))).comp (hh'.comp hι'')
  · have hxK : x ∉ K := fun h' => hx (hKU h')
    have heq : domainImplant f q U ι h =ᶠ[𝓝[s] x] f :=
      (eventually_nhdsWithin_of_eventually_nhds (hK.isOpen_compl.mem_nhds hxK)).mono
        fun y hy => hι.domainImplant_eq hfix hy
    rwa [heq.mfderivWithin_eq (hι.domainImplant_eq hfix hxK)]

end DiscEmbedding
