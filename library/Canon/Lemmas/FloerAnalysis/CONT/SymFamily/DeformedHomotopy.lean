/-
Whitney disks under the diffeomorphisms of the symmetric products of a deformation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DeformedProduct
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk

/-!
# Whitney disks in the symmetric products of a deformation

Diffeomorphisms of the symmetric products of a deformation that depend continuously on the
parameter and are the identity of the points outside a set `W` that the two subsets of a Whitney
disk avoid carry the disk to one that is homotopic, through Whitney disks, to the disk with the
same points.  So classes of Whitney disks and their multiplicities are unchanged by them.

## Main results

* `FloerAnalysis.Beltrami.Deformation.isWhitneyDisk_comp`: the image is a Whitney disk.
* `FloerAnalysis.Beltrami.Deformation.homotopicWith_comp`: it is homotopic to the disk with the
  same points.
-/

noncomputable section

open Set Function Filter HeegaardFloer
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.Beltrami.Deformation

variable {S : Type} {S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {D : Deformation S S'} {d : ℕ} {t₀ : ℝ} {τ : ℝ → ℝ}
  {Φ : ∀ a, SymmetricProductSpace (D.At t₀) d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (D.At (τ a)) d}
  {W A B : Set (SymmetricProductSpace (D.At t₀) d)} {x y : SymmetricProductSpace (D.At t₀) d}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace (D.At t₀) d)}

/-- The points of an unordered tuple read in the surface at another parameter, as a continuous
map. -/
def identifyMap (D : Deformation S S') (t t' : ℝ) :
    C(SymmetricProductSpace (D.At t) d, SymmetricProductSpace (D.At t') d) :=
  ⟨SymmetricProductSpace.map (D.identify t t'),
    continuousOn_univ.1 ((SymmetricProductSpace.continuousOn_map isOpen_univ
      (D.identify t t').continuous.continuousOn).mono fun _ _ p _ => mem_univ p)⟩

omit [Nonempty S] in
/-- A map of the symmetric product that agrees with the identity of the points outside `W`
carries Whitney disks for sets outside `W` to Whitney disks. -/
theorem isWhitneyDisk_comp {t : ℝ}
    (f : C(SymmetricProductSpace (D.At t₀) d, SymmetricProductSpace (D.At t) d))
    (hf : ∀ z ∉ W, f z = D.identifyMap t₀ t z) (hA : Disjoint A W) (hB : Disjoint B W)
    (hx : x ∉ W) (hy : y ∉ W) (hu : IsWhitneyDisk A B x y u) :
    IsWhitneyDisk (D.identifyMap t₀ t '' A) (D.identifyMap t₀ t '' B) (D.identifyMap t₀ t x)
      (D.identifyMap t₀ t y) (f.comp u) := by
  obtain ⟨h1, h2, h3, h4⟩ := hu
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [ContinuousMap.comp_apply, h1 z hz, hf x hx]
  · rw [ContinuousMap.comp_apply, h2 z hz, hf y hy]
  · exact ⟨_, h3 z hz hre, (hf _ (disjoint_left.1 hA (h3 z hz hre))).symm⟩
  · exact ⟨_, h4 z hz hre, (hf _ (disjoint_left.1 hB (h4 z hz hre))).symm⟩

/-- **The image of a Whitney disk is homotopic to the disk with the same points.** -/
theorem homotopicWith_comp (hτ₀ : τ t₀ = t₀)
    (hW : ∀ a, ∀ p : Fin d → D.At t₀, SymmetricProductSpace.mk p ∉ W →
      Φ a (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => D.identify t₀ (τ a) (p k))
    (hcont : Continuous fun q : ℝ × SymmetricProductSpace (D.At t₀) d =>
      SymmetricProductSpace.map (D.toBase (τ q.1)) (Φ q.1 q.2))
    (hbase : ∀ a, τ a = t₀ → ∀ z, SymmetricProductSpace.map (D.toBase (τ a)) (Φ a z) =
      SymmetricProductSpace.map (D.toBase t₀) z)
    (hA : Disjoint A W) (hB : Disjoint B W) (hx : x ∉ W) (hy : y ∉ W)
    (hu : IsWhitneyDisk A B x y u) (a : ℝ) :
    ((Φ a).toHomeomorph : C(SymmetricProductSpace (D.At t₀) d,
        SymmetricProductSpace (D.At (τ a)) d)).comp u |>.HomotopicWith
      ((D.identifyMap t₀ (τ a)).comp u)
      (IsWhitneyDisk (D.identifyMap t₀ (τ a) '' A) (D.identifyMap t₀ (τ a) '' B)
        (D.identifyMap t₀ (τ a) x) (D.identifyMap t₀ (τ a) y)) := by
  set m : C(SymmetricProductSpace S d, SymmetricProductSpace (D.At (τ a)) d) :=
    ⟨SymmetricProductSpace.map (D.toBase (τ a)).symm, continuousOn_univ.1
      ((SymmetricProductSpace.continuousOn_map isOpen_univ
        (D.toBase (τ a)).symm.continuous.continuousOn).mono fun _ _ p _ => mem_univ p)⟩ with hm
  let F : ℝ → C(SymmetricProductSpace (D.At t₀) d, SymmetricProductSpace (D.At (τ a)) d) :=
    fun b => m.comp ⟨fun z => SymmetricProductSpace.map (D.toBase (τ b)) (Φ b z),
      hcont.comp (Continuous.prodMk_right b)⟩
  have hFW : ∀ b, ∀ z ∉ W, F b z = D.identifyMap t₀ (τ a) z := by
    intro b z hz
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
    show SymmetricProductSpace.map (D.toBase (τ a)).symm (SymmetricProductSpace.map
      (D.toBase (τ b)) (Φ b (SymmetricProductSpace.mk p))) =
      SymmetricProductSpace.map (D.identify t₀ (τ a)) (SymmetricProductSpace.mk p)
    rw [hW b p hz, SymmetricProductSpace.map_mk, SymmetricProductSpace.map_mk,
      SymmetricProductSpace.map_mk]
    rfl
  refine ⟨{
    toFun := fun w => F ((1 - (w.1 : ℝ)) * a + (w.1 : ℝ) * t₀) (u w.2)
    continuous_toFun := ?_
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_
    prop' := fun s => ?_ }⟩
  · have hs : Continuous fun w : unitInterval × Metric.closedBall (0 : ℂ) 1 => (w.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact m.continuous.comp (hcont.comp ((((continuous_const.sub hs).mul continuous_const).add
      (hs.mul continuous_const)).prodMk (u.continuous.comp continuous_snd)))
  · simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    show SymmetricProductSpace.map (D.toBase (τ a)).symm
      (SymmetricProductSpace.map (D.toBase (τ a)) (Φ a (u z))) = _
    rw [SymmetricProductSpace.map_map, show ⇑(D.toBase (τ a)).symm ∘ ⇑(D.toBase (τ a)) =
      fun p => p from funext (D.toBase (τ a)).symm_apply_apply, SymmetricProductSpace.map_id']
    rfl
  · simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    show SymmetricProductSpace.map (D.toBase (τ a)).symm
      (SymmetricProductSpace.map (D.toBase (τ t₀)) (Φ t₀ (u z))) =
      SymmetricProductSpace.map (D.identify t₀ (τ a)) (u z)
    rw [hbase t₀ hτ₀, SymmetricProductSpace.map_map]
    rfl
  · obtain ⟨b, hb⟩ : ∃ b, b = (1 - (s : ℝ)) * a + (s : ℝ) * t₀ := ⟨_, rfl⟩
    have h := isWhitneyDisk_comp (F b) (hFW b) hA hB hx hy hu
    convert h using 1
    ext z : 1
    rw [hb]
    rfl

end FloerAnalysis.Beltrami.Deformation
