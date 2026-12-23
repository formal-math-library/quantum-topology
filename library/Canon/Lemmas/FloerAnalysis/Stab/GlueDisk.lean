/-
Discs of a stabilised surface made of an old disc and a constant.
-/
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FloerAnalysis.Stab.SplitDisk
import Canon.Lemmas.FloerAnalysis.Stab.SplitTorus

/-!
# The discs of a split structure

Let the structures on the product piece be the product of structures on the old symmetric product,
depending on the point of `W`, with the complex structure of `W`.  An old holomorphic disc with a
constant added is holomorphic, and a holomorphic disc of the stabilised tori with values in the
piece is of this form, as its component in `W` is constant.

## Main results

* `FloerAnalysis.Stab.glueDisk`: an old disc with a constant point added.
* `FloerAnalysis.Stab.isHolomorphicDisk_glueDisk`: it is holomorphic.
* `FloerAnalysis.Stab.exists_isComponents`: a holomorphic disc in the piece has two components.
* `FloerAnalysis.Stab.exists_eq_glueDisk`: a holomorphic disc in the piece is of this form.
-/

open Set Metric SymmetricProductSpace Filter

open HeegaardFloer (torus IsWhitneyDisk IsHolomorphicDisk diskExtension stripCoordinate)

open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Stab

variable {S : Type*} [TopologicalSpace S] {S' : Type*} [TopologicalSpace S'] {d : ℕ}

/-- An old disc with a constant point `c` added, as a map into the stabilised symmetric product;
it is the constant at a value of no significance when the disc leaves the domain of `e`. -/
noncomputable def glueDisk (e : OpenPartialHomeomorph S S') (c : S')
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1)) :=
  open Classical in
  if h : ∀ z, ∀ x ∈ points (u z), x ∈ e.source then
    ⟨fun z => gluePoint e (u z, c), by
      have hm : Continuous fun z => mapPoints d e (u z) :=
        (mapPoints d e).continuousOn.comp_continuous u.continuous h
      exact continuous_appendPoint.comp (hm.prodMk continuous_const)⟩
  else ContinuousMap.const _ (gluePoint e (u ⟨0, mem_closedBall_self zero_le_one⟩, c))

variable {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : S'} {a b : Fin d → Set S}
  {A B : Set S'}

/-- The values of an old disc with a point added. -/
theorem glueDisk_apply {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (z : closedBall (0 : ℂ) 1) :
    glueDisk e c u z = gluePoint e (u z, c) := by
  rw [glueDisk, dif_pos hu]
  rfl

/-- Adding the point is injective on the discs in the domain of `e`. -/
theorem glueDisk_injective (h : Disjoint e.target W) (hc : c ∈ W)
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (hv : ∀ z, ∀ x ∈ points (v z), x ∈ e.source)
    (he : glueDisk e c u = glueDisk e c v) : u = v := by
  ext1 z
  have h' := ContinuousMap.congr_fun he z
  rw [glueDisk_apply hu, glueDisk_apply hv] at h'
  exact congrArg Prod.fst (injOn_gluePoint h ⟨hu z, hc⟩ ⟨hv z, hc⟩ h')

/-- An old Whitney disc with the new crossing added is a Whitney disc of the stabilised tori. -/
theorem isWhitneyDisk_glueDisk (hcA : c ∈ A) (hcB : c ∈ B) {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (hu : IsWhitneyDisk (torus a) (torus b) x y u) :
    IsWhitneyDisk (torus (Fin.cons A fun k => e '' a k)) (torus (Fin.cons B fun k => e '' b k))
      (gluePoint e (x, c)) (gluePoint e (y, c)) (glueDisk e c u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  simp only [IsWhitneyDisk, glueDisk_apply hs, torus_cons]
  exact ⟨fun z hz => by rw [h1 z hz], fun z hz => by rw [h2 z hz],
    fun z hz hre => mem_image_of_mem _ ⟨h3 z hz hre, hcA⟩,
    fun z hz hre => mem_image_of_mem _ ⟨h4 z hz hre, hcB⟩⟩

/-- A point of the old surface lies on a value of a disc exactly when its image lies on the value
with a point of `W` added. -/
theorem mem_points_gluePoint_iff (h : Disjoint e.target W) {q : SymmetricProductSpace S d × S'}
    (hq : q ∈ piece d e W) {p : S} (hp : p ∈ e.source) :
    e p ∈ points (gluePoint e q) ↔ p ∈ points q.1 := by
  rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map]
  constructor
  · rintro (h' | ⟨y, hy, hye⟩)
    · exact absurd hq.2 (fun h2 => disjoint_left.1 h (e.map_source hp) (h' ▸ h2))
    · exact e.injOn (hq.1 y hy) hp hye ▸ hy
  · exact fun h' => Or.inr ⟨p, h', rfl⟩

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] [RiemannSurface S'] [Nonempty S'] in
/-- A map of the plane into a surface whose real derivative commutes with `i` at a point is
complex differentiable there. -/
theorem mdifferentiableAt_complex_of_real {f : ℂ → S'} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hI : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z Complex.I : ℂ) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z (1 : ℂ))) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z := by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z with hL
  have hd : HasFDerivAt _ L z := HeegaardFloer.StandardDisk.hasFDerivAt_chartAt_comp hf hL
  have hg : DifferentiableAt ℂ (fun w => chartAt ℂ (f z) (f w)) z :=
    differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hd.differentiableAt, by rw [hd.fderiv]; exact hI⟩
  rw [mdifferentiableAt_iff_target]
  refine ⟨hf.continuousAt, mdifferentiableAt_iff_differentiableAt.2 ?_⟩
  simpa [extChartAt, Function.comp_def] using hg

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [Nonempty S'] in
/-- A holomorphic disc in `W` between two curves that meet its corner is constant when their union
is thin and its complement in `W` is connected and escapes every compact set. -/
theorem eq_const_of_mapsTo_punctured (hint : interior (A ∪ B) = ∅)
    (hconn : IsPreconnected (W \ (A ∪ B)))
    (hcpt : ∀ C ⊆ W, IsCompact C → ¬ W \ (A ∪ B) ⊆ C) {f : C(closedBall (0 : ℂ) 1, S')}
    (hf : ∀ z, f z ∈ W) {p q : S'} (hw : IsWhitneyDisk A B p q f)
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension f) z) :
    ∀ z, f z = p := by
  have hbdry : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z ∈ A ∪ B := fun z hz => by
    rcases le_total 0 (z : ℂ).re with hre | hre
    · exact Or.inl (hw.2.2.1 z hz hre)
    · exact Or.inr (hw.2.2.2 z hz hre)
  have hk := eq_of_mapsTo_punctured (W := W) (L := A ∪ B) hint hconn hcpt
    (f := diskExtension f) (HeegaardFloer.MultiplicityUnique.continuousOn_diskExtension f) hol
    (fun z hz => by rw [diskExtension, dif_pos hz]; exact hf _) (fun z hz => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
      rw [diskExtension, dif_pos hz']
      exact hbdry ⟨z, hz'⟩ (mem_sphere_zero_iff_norm.1 hz))
  let z₀ : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  intro z
  have h1 := hk z z.2
  have h2 := hk z₀ z₀.2
  rw [diskExtension, dif_pos z.2] at h1
  rw [diskExtension, dif_pos z₀.2] at h2
  exact h1.trans (h2.symm.trans (hw.1 z₀ rfl))

/-- The structures `J'` on the piece are split: the product of the structures `K s p` on the old
symmetric product with the complex structure of `W`. -/
def IsSplit (e : OpenPartialHomeomorph S S') (W : Set S')
    (K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ piece d e W, ∀ (v : Fin d → ℂ) (τ : ℂ),
    J' s (gluePoint e q) (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (gluePoint (d := d) e) q ((v, τ) : (Fin d → ℂ) × ℂ)) =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) q
        ((K s q.2 q.1 v, Complex.I * τ) : (Fin d → ℂ) × ℂ)

variable {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace S' (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) x}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)

include he hes

/-- The derivative of a glued pair of maps of the plane, applied to a vector. -/
theorem mfderiv_gluePoint_comp {f : ℂ → SymmetricProductSpace S d × S'} {z : ℂ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) f z)
    (hz : f z ∈ piece d e W) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun y => gluePoint e (f y)) z v =
      mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) (f z)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => (f y).1) z v,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => (f y).2) z v) : (Fin d → ℂ) × ℂ) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y => (f y).1) z := hf.fst
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y => (f y).2) z := hf.snd
  have hp := h1.hasMFDerivAt.prodMk h2.hasMFDerivAt
  have hh := HasMFDerivAt.comp z
    ((contMDiffAt_gluePoint he hes hz).mdifferentiableAt (by simp)).hasMFDerivAt hp
  exact DFunLike.congr_fun (hh.mfderiv :) v

/-- The components `u₁`, `e₂` of a disc `v` in the product piece, with the Cauchy–Riemann
equations of the two factors. -/
structure IsComponents (e : OpenPartialHomeomorph S S') (W : Set S')
    (K : ℝ → S' → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (e₂ : C(closedBall (0 : ℂ) 1, S'))
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))) : Prop where
  mem_piece : ∀ z, (u₁ z, e₂ z) ∈ piece d e W
  eq_gluePoint : ∀ z, v z = gluePoint e (u₁ z, e₂ z)
  contMDiffAt : ∀ z ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞
    (fun y => (diskExtension u₁ y, diskExtension e₂ y)) z
  equation : ∀ z ∈ ball (0 : ℂ) 1,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
        K (stripCoordinate z) (diskExtension e₂ z) (diskExtension u₁ z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ)) ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e₂) z Complex.I : ℂ) =
        Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension e₂) z (1 : ℂ))

variable {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {e₂ : C(closedBall (0 : ℂ) 1, S')}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}

omit he hes [RiemannSurface S'] [Nonempty S'] in
/-- The component in `W` is holomorphic. -/
theorem IsComponents.mdifferentiableAt (h : IsComponents e W K u₁ e₂ v) :
    ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e₂) z := fun z hz =>
  mdifferentiableAt_complex_of_real ((h.contMDiffAt z hz).snd.mdifferentiableAt (by simp))
    (h.equation z hz).2

omit he hes [RiemannSurface S'] [Nonempty S'] in
/-- The old component is holomorphic when the structures at the values of the new one are the old
ones. -/
theorem IsComponents.isHolomorphicDisk_old (h : IsComponents e W K u₁ e₂ v)
    (hK : ∀ z, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      (∀ p ∈ points x, p ∈ e.source) → K s (e₂ z) x = J s x) :
    IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₁ := by
  refine ⟨fun z hz => (h.contMDiffAt z hz).fst.contMDiffWithinAt, fun z hz => ?_⟩
  have hz' := ball_subset_closedBall hz
  have h1 : diskExtension e₂ z = e₂ ⟨z, hz'⟩ := by rw [diskExtension, dif_pos hz']
  rw [(h.equation z hz).1, h1, hK _ _
    (HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz) _
    (fun p hp => (h.mem_piece ⟨z, hz'⟩).1 p (by rwa [diskExtension, dif_pos hz'] at hp))]

/-- A disc with such components is holomorphic. -/
theorem IsComponents.isHolomorphicDisk (h : IsComponents e W K u₁ e₂ v)
    (hJ' : IsSplit e W K J') : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' v := by
  set f : ℂ → SymmetricProductSpace S d × S' :=
    fun z => (diskExtension u₁ z, diskExtension e₂ z)
  have hmem : ∀ z, f z ∈ piece d e W := fun z => by
    simp only [f, diskExtension]
    split_ifs <;> exact h.mem_piece _
  have hext : diskExtension v = fun z => gluePoint e (f z) := by
    funext z
    simp only [f, diskExtension]
    split_ifs <;> exact h.eq_gluePoint _
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [hext]
    exact ((contMDiffAt_gluePoint he hes (hmem z)).comp z
      (h.contMDiffAt z hz)).contMDiffWithinAt
  · have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) f z :=
      (h.contMDiffAt z hz).mdifferentiableAt (by simp)
    have hst := HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz
    rw [hext, mfderiv_gluePoint_comp he hes hmd (hmem z),
      mfderiv_gluePoint_comp he hes hmd (hmem z)]
    refine Eq.trans ?_ (hJ' _ hst _ (hmem z) _ _).symm
    congr 1
    exact Prod.ext (h.equation z hz).1 (h.equation z hz).2

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] [RiemannSurface S'] [Nonempty S']
  [ChartedSpace ℂ S'] he hes in
/-- The extension of an old disc lies in the tuples of the domain of `e` when the disc does. -/
theorem diskExtension_mem_source {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ x ∈ points (u z), x ∈ e.source) (z : ℂ) :
    ∀ x ∈ points (diskExtension u z), x ∈ e.source := by
  simp only [diskExtension]
  split_ifs <;> exact hs _

/-- An old holomorphic disc with the point `c` added is holomorphic, when the structures at `c`
are the old ones. -/
theorem isHolomorphicDisk_glueDisk (hJ' : IsSplit e W K J') (hc : c ∈ W)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      (∀ p ∈ points x, p ∈ e.source) → K s c x = J s x)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ x ∈ points (u z), x ∈ e.source)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' (glueDisk e c u) := by
  have hext : diskExtension (ContinuousMap.const (closedBall (0 : ℂ) 1) c) = fun _ => c := by
    funext z
    simp only [diskExtension]
    split_ifs <;> rfl
  refine IsComponents.isHolomorphicDisk he hes (u₁ := u) (e₂ := ContinuousMap.const _ c)
    ⟨fun z => ⟨hs z, hc⟩, fun z => glueDisk_apply hs z, fun z hz => ?_, fun z hz => ?_⟩ hJ'
  · rw [hext]
    exact ((hu.1 z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).prodMk contMDiffAt_const
  · rw [hext, hK _ (HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz) _
      (diskExtension_mem_source hs z)]
    refine ⟨hu.2 z hz, ?_⟩
    simp only [mfderiv_const]
    exact (mul_zero Complex.I).symm

/-- A holomorphic disc of the stabilised tori with values in the product piece has components:
an old Whitney disc and a disc of the new curves, solving the equations of the two factors. -/
theorem exists_isComponents (hJ' : IsSplit e W K J') (h : Disjoint e.target W) (hW : IsOpen W)
    (hA : A ⊆ W) (hB : B ⊆ W) {p q : S'} (hp : p ∈ A) (hq : q ∈ A)
    (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus a) (hy : y ∈ torus a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hu : IsWhitneyDisk (torus (Fin.cons A fun k => e '' a k))
      (torus (Fin.cons B fun k => e '' b k)) (gluePoint e (x, p)) (gluePoint e (y, q)) u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' u)
    (hmem : ∀ z, ∀ r ∈ points (u z), r ∈ e.target ∪ W) :
    ∃ (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (e₂ : C(closedBall (0 : ℂ) 1, S')),
      IsWhitneyDisk (torus a) (torus b) x y u₁ ∧ IsWhitneyDisk A B p q e₂ ∧
        IsComponents e W K u₁ e₂ u := by
  classical
  let z₀ : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  have hxc : (x, p) ∈ piece d e W := mem_piece_of_mem_torus ha hx (hA hp)
  have hyc : (y, q) ∈ piece d e W := mem_piece_of_mem_torus ha hy (hA hq)
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hcount : (points (u z₀)).countP (· ∈ W) = 1 := by
    have hno : ∀ r ∈ (points x).map e, r ∉ W := fun r hr => by
      obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 hr
      exact disjoint_left.1 h (e.map_source (hxc.1 r' hr'))
    rw [hu.1 z₀ rfl, points_gluePoint, Multiset.countP_cons_of_pos _ hxc.2,
      Multiset.countP_eq_zero.2 hno]
  obtain ⟨v, e₂, hsplit⟩ := exists_split e.open_target hW h u hmem hcount
  have hv : ∀ z, v z ∈ (mapPoints d e).target := fun z => (hsplit z).2.1
  set u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun z => (mapPoints d e).symm (v z),
      (mapPoints d e).continuousOn_symm.comp_continuous v.continuous hv⟩ with hu₁
  have hmem' : ∀ z, (u₁ z, e₂ z) ∈ piece d e W := fun z =>
    ⟨(mapPoints d e).map_target (hv z), (hsplit z).2.2⟩
  have heq : ∀ z, u z = gluePoint e (u₁ z, e₂ z) := fun z => by
    rw [(hsplit z).1]
    exact congrArg (fun t => appendPoint (t, e₂ z)) ((mapPoints d e).right_inv (hv z)).symm
  -- the values on the boundary and at the corners
  have hbd : ∀ {a' : Fin d → Set S} {A' : Set S'}, (∀ k, a' k ⊆ e.source) → A' ⊆ W → ∀ z,
      u z ∈ torus (Fin.cons A' fun k => e '' a' k) → u₁ z ∈ torus a' ∧ e₂ z ∈ A' := by
    intro a' A' ha' hA' z hz
    rw [torus_cons, heq] at hz
    obtain ⟨⟨t, r⟩, ⟨ht, hr⟩, htr⟩ := hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injOn_gluePoint h
      (mem_piece_of_mem_torus ha' ht (hA' hr)) (hmem' z) htr
    exact ⟨ht, hr⟩
  have hcor : ∀ {x' : SymmetricProductSpace S d} {r : S'}, (x', r) ∈ piece d e W → ∀ z,
      u z = gluePoint e (x', r) → u₁ z = x' ∧ e₂ z = r := fun hr z hz =>
    Prod.mk.injEq .. ▸ injOn_gluePoint h (hmem' z) hr ((heq z).symm.trans hz)
  -- the pair of components is smooth
  set f : ℂ → SymmetricProductSpace S d × S' :=
    fun z => (diskExtension u₁ z, diskExtension e₂ z) with hf
  have hfmem : ∀ z, f z ∈ piece d e W := fun z => by
    simp only [hf, diskExtension]
    split_ifs <;> exact hmem' _
  have hfu : diskExtension u = fun z => gluePoint e (f z) := by
    funext z
    simp only [hf, diskExtension]
    split_ifs <;> exact heq _
  have hfc : ∀ z ∈ ball (0 : ℂ) 1, ContinuousAt f z := fun z hz =>
    ((HeegaardFloer.MultiplicityUnique.continuousOn_diskExtension u₁).prodMk
      (HeegaardFloer.MultiplicityUnique.continuousOn_diskExtension e₂)).continuousAt
        (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
  have hsm : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) ∞ f z := fun z hz =>
    contMDiffAt_of_gluePoint_comp he hes h (hfc z hz) (hfmem z)
      (hfu ▸ (hol.1 z hz).contMDiffAt (isOpen_ball.mem_nhds hz))
  refine ⟨u₁, e₂, ⟨fun z hz => (hcor hxc z (hu.1 z hz)).1,
      fun z hz => (hcor hyc z (hu.2.1 z hz)).1,
      fun z hz hre => (hbd ha hA z (hu.2.2.1 z hz hre)).1,
      fun z hz hre => (hbd hb hB z (hu.2.2.2 z hz hre)).1⟩,
    ⟨fun z hz => (hcor hxc z (hu.1 z hz)).2, fun z hz => (hcor hyc z (hu.2.1 z hz)).2,
      fun z hz hre => (hbd ha hA z (hu.2.2.1 z hz hre)).2,
      fun z hz hre => (hbd hb hB z (hu.2.2.2 z hz hre)).2⟩,
    ⟨hmem', heq, hsm, fun z hz => ?_⟩⟩
  have hmd := (hsm z hz).mdifferentiableAt (by simp)
  have hz' := hol.2 z hz
  rw [hfu, mfderiv_gluePoint_comp he hes hmd (hfmem z),
    mfderiv_gluePoint_comp he hes hmd (hfmem z)] at hz'
  have hz'' := (bijective_mfderiv_gluePoint he hes h (hfmem z)).1 (hz'.trans
    (hJ' _ (HeegaardFloer.MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hfmem z) _ _))
  exact Prod.mk.injEq .. ▸ hz''

/-- A holomorphic disc of the stabilised tori with values in the product piece is an old
holomorphic disc with the constant `c` added. -/
theorem exists_eq_glueDisk (hJ' : IsSplit e W K J')
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace S d,
      (∀ p ∈ points x, p ∈ e.source) → K s c x = J s x)
    (h : Disjoint e.target W) (hW : IsOpen W) (hA : A ⊆ W) (hB : B ⊆ W) (hcA : c ∈ A)
    (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    (hint : interior (A ∪ B) = ∅) (hconn : IsPreconnected (W \ (A ∪ B)))
    (hcpt : ∀ C ⊆ W, IsCompact C → ¬ W \ (A ∪ B) ⊆ C)
    {x y : SymmetricProductSpace S d} (hx : x ∈ torus a) (hy : y ∈ torus a)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + 1))}
    (hu : IsWhitneyDisk (torus (Fin.cons A fun k => e '' a k))
      (torus (Fin.cons B fun k => e '' b k)) (gluePoint e (x, c)) (gluePoint e (y, c)) u)
    (hol : IsHolomorphicDisk 𝓘(ℝ, Fin (d + 1) → ℂ) J' u)
    (hmem : ∀ z, ∀ p ∈ points (u z), p ∈ e.target ∪ W) :
    ∃ u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, ∀ p ∈ points (u₁ z), p ∈ e.source) ∧ glueDisk e c u₁ = u ∧
      IsWhitneyDisk (torus a) (torus b) x y u₁ ∧ IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u₁ := by
  obtain ⟨u₁, e₂, hw₁, hw₂, hc⟩ :=
    exists_isComponents he hes hJ' h hW hA hB hcA hcA ha hb hx hy hu hol hmem
  have hconst := eq_const_of_mapsTo_punctured hint hconn hcpt (fun z => (hc.mem_piece z).2) hw₂
    hc.mdifferentiableAt
  refine ⟨u₁, fun z => (hc.mem_piece z).1, ?_, hw₁,
    hc.isHolomorphicDisk_old fun z s hs x hx => by rw [hconst z]; exact hK s hs x hx⟩
  ext1 z
  rw [glueDisk_apply (fun z => (hc.mem_piece z).1), hc.eq_gluePoint, hconst]

end FloerAnalysis.Stab
