/-
The domains of the discs of the structures of a trivialised family near the base parameter.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.CONT.FamilyLift
import Canon.Lemmas.FloerAnalysis.CPT.AvoidDivisor

/-!
# Domains of discs near a parameter

Let `u` be a disc of a path that is, on `V`, the complex structure of `T t` pulled back by `Φ t`.
Its image by `Φ t` is holomorphic near the divisors of the marked points, and is homotopic, away
from them on the boundary, to the image of any disc of its class by the map of the surfaces, which
keeps multiplicities.  So the class has a non-negative domain (Ozsváth and Szabó, Holomorphic
disks, Lemma 3.2 and p.50).

## Main results

* `FloerAnalysis.IsTrivialisedFamily.exists_nonneg_isDomain`: the domain is non-negative.
* `FloerAnalysis.IsTrivialisedFamily.exists_avoid_basepoints`: the discs of classes of multiplicity
  zero at the basepoints avoid an open set about them.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter Function
  Metric SymmetricProductSpace

namespace FloerAnalysis.IsTrivialisedFamily

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ t : E} {r : ℝ} {V W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)
  {a b : Fin d → Set S} {B : Set S} {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus a) (torus b) x y}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

include hF

/-- **Positivity at one point.**  Let the divisor of a point `q` off the curves lie in `V`.  For a
parameter in a ball in `U` around the base, the class of a disc of a path that is the pulled back
complex structure on `V` has non-negative multiplicity at `q`, and where it is zero the disc,
followed by the comparison map, never passes through `q`. -/
theorem nonneg_of_hasClassMultiplicity (hr : ball a₀ r ⊆ U) (ht : t ∈ ball a₀ r)
    (hg : IsInvariantI g) (hVo : IsOpen V) (hT : Disjoint V (torus a ∪ torus b)) (hWV : W ⊆ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) {q : S}
    (hq : q ∉ ⋃ k, a k ∪ b k)
    (hqV : ∀ p : Fin d → S, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ V) {n : ℤ}
    (hn : HasClassMultiplicity SymmetricProductSpace.mk a b q φ n) :
    0 ≤ n ∧ (n = 0 → ∀ z, q ∉ points (comparisonMap h Φ t (u z))) := by
  obtain ⟨-, hW, hφ, hsm, hhol⟩ := hu
  obtain ⟨v, hv, hvφ, hvn⟩ := hn
  have htU : t ∈ U := hr ht
  obtain ⟨u', hu', -, huu'⟩ := hF.exists_homotopicWith_comparisonMap hr ht
    (Disjoint.mono_left hWV (hT.mono_right subset_union_left)).symm
    (Disjoint.mono_left hWV (hT.mono_right subset_union_right)).symm hW
  set C := SymFamily.symmetricMap (d := d) (h t) with hCdef
  set P : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (T t) d) → Prop := fun m =>
    ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      m z ∉ SymmetricProductSpace.mk '' {p | ∃ k, p k = h t q} with hPdef
  have hCu : ∀ z, diskExtension (C.comp u') z = Φ t (diskExtension u z) := fun z => by
    simp only [diskExtension, ContinuousMap.comp_apply, hu']
    split_ifs <;> exact map_comparisonMap t _
  have hP : ∀ m, IsWhitneyDisk (torus a) (torus b) x y m → P (C.comp m) := by
    intro m hm z hz hmem
    obtain ⟨p', ⟨k, hk⟩, hp'⟩ := hmem
    have hzb : (z : ℂ) ∈ closedBall (0 : ℂ) 1 := z.2
    obtain ⟨p'', hp'', k', hk'⟩ := (SymFamily.exists_entry_symmetricMap_iff (h t) (m z) q).1
      ⟨p', hp', k, hk⟩
    have hb' : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_of_mem_points hm hq hzb (by
      rw [diskExtension, dif_pos hzb, ← hp'']
      exact mem_points_mk.2 ⟨k', hk'⟩)
    simp [hz] at hb'
  obtain ⟨H⟩ := ((WhitneyClass.mk_eq_mk_iff ⟨v, hv⟩ ⟨u, hW⟩).1 (hvφ.trans hφ.symm)).trans huu'
  have hH : ContinuousMap.HomotopicWith (C.comp v) (C.comp u') P := ⟨{
    toContinuousMap := C.comp H.toHomotopy.toContinuousMap
    map_zero_left := fun z => congrArg C (H.apply_zero z)
    map_one_left := fun z => congrArg C (H.apply_one z)
    prop' := fun s => hP _ (H.prop s) }⟩
  refine (Polygon.nonneg_of_homotopicWith ((Φ t).toHomeomorph.isOpenMap V hVo) ?_
    (J := fun _ x => complexStructure (SymmetricProductSpace (T t) d) x) (fun _ _ _ _ _ => rfl)
    ?_ (fun z hz hzV => ?_) (P := P) (fun _ hm => hm) hH
    (SymFamily.hasMultiplicity_symmetricMap (h t) (hF.isOrientationPreservingOn htU hg)
      hvn)).imp_right
      fun hzero h0 z hz => hzero h0 z ?_
  rotate_right
  · obtain ⟨p', hp'⟩ := mk_surjective (u' z)
    have hzp : q ∈ points (SymmetricProductSpace.mk p') := by rw [hp', hu']; exact hz
    obtain ⟨k, hk⟩ := mem_points_mk.1 hzp
    refine ⟨fun j => h t (p' j), ⟨k, congrArg (h t) hk⟩, ?_⟩
    rw [ContinuousMap.comp_apply, ← hp', SymFamily.symmetricMap_mk]
  · rintro _ ⟨p', ⟨k, hk⟩, rfl⟩
    have h' := hF.mk_comp_mem_image htU hWV (p := fun j => (h t).symm (p' j))
      (hqV _ ⟨k, by rw [hk, (h t).symm_apply_apply]⟩)
    simp only [(h t).apply_symm_apply] at h'
    exact h'
  · exact ((Φ t).contMDiff.comp_contMDiffOn hsm).congr fun z _ => hCu z
  · have hzV' : diskExtension u z ∈ V := by
      obtain ⟨y', hy', hyz⟩ := hzV
      exact (Φ t).injective (hyz.trans (hCu z)) ▸ hy'
    rw [show diskExtension (C.comp u') = fun y => Φ t (diskExtension u y) from funext hCu]
    refine planeDeriv_apply_of_pullbackPath t
      (((hsm z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
      (s := stripCoordinate z) ((hhol z hz).trans ?_)
    rw [hJV _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ hzV']
    rfl

/-- **Positivity near a parameter.**  For a parameter in a ball in `U` around the base, the class
of a disc of a path that is the pulled back complex structure on `V` has a domain without
negative coefficient. -/
theorem exists_nonneg_isDomain (hr : ball a₀ r ⊆ U) (ht : t ∈ ball a₀ r)
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) (hB : MeetsEveryRegion a b B)
    (hV : IsNearlySymmetricData SymmetricProductSpace.mk B (torus a ∪ torus b) V g) (hWV : W ⊆ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJV : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
      pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ) :
    ∃ f, IsDomain a b φ f ∧ ∀ p ∈ offCurves a b, 0 ≤ f p := by
  obtain ⟨hVo, -, hBV, hT, hg⟩ := hV
  obtain ⟨f, hf⟩ := exists_isDomain φ
  refine ⟨f, hf, fun p hp => ?_⟩
  rw [offCurves_eq] at hp
  obtain ⟨q, hqB, hq, hqn⟩ := exists_mem_marked_hasClassMultiplicity ha hb hB hp
    ((hf p (by rwa [offCurves_eq]) _).2 rfl)
  exact (hF.nonneg_of_hasClassMultiplicity hr ht hg hVo hT hWV hJV hu hq
    (fun p' ⟨k, hk⟩ => hBV ⟨p', ⟨k, hk ▸ hqB⟩, rfl⟩) hqn).1

/-- **Avoidance of the basepoints near a parameter.**  About points off the curves whose divisors
lie in `V` there is an open set that no disc of a class of multiplicity zero at all of them, for a
parameter in a ball in `U` around the base, followed by the comparison map, meets. -/
theorem exists_avoid_basepoints (hr : ball a₀ r ⊆ U) (hg : IsInvariantI g)
    (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k)) {m : ℕ} {w : Fin m → S}
    (hw : ∀ i, w i ∉ ⋃ k, a k ∪ b k) (hVo : IsOpen V) (hT : Disjoint V (torus a ∪ torus b))
    (hWV : W ⊆ V)
    (hwV : ∀ i (p : Fin d → S), (∃ k, p k = w i) → SymmetricProductSpace.mk p ∈ V) :
    ∃ N : Set S, IsOpen N ∧ (∀ i, w i ∈ N) ∧
      ∀ t ∈ ball a₀ r, ∀ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J s x =
          pullbackPath (Φ t) (complexStructurePath (SymmetricProductSpace (T t) d)) s x) →
        ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y),
          IsWFree a b w φ → ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ,
            ∀ z, ∀ q ∈ points (comparisonMap h Φ t (u z)), q ∉ N := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  set O : Set S := (⋃ k, a k ∪ b k)ᶜ
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun k => (ha k).union (hb k)).isOpen_compl
  refine ⟨(⋃ i, connectedComponentIn O (w i)) ∩
      {q | ∀ p : Fin d → S, (∃ k, p k = q) → SymmetricProductSpace.mk p ∈ V},
    (isOpen_iUnion fun i => hOo.connectedComponentIn).inter (isOpen_setOf_divisor_subset hVo),
    fun i => ⟨mem_iUnion.2 ⟨i, mem_connectedComponentIn (hw i)⟩, hwV i⟩, ?_⟩
  rintro t ht J hJV x y φ hφ u hu z q hqz ⟨hcomp, hqV⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hcomp
  exact (hF.nonneg_of_hasClassMultiplicity hr ht hg hVo hT hWV hJV hu
    (connectedComponentIn_subset O (w i) hi) hqV
    (CLS.hasClassMultiplicity_of_mem_connectedComponentIn ha hb (hw i) hi
      ((hφ i 0).2 rfl))).2 rfl z hqz

end FloerAnalysis.IsTrivialisedFamily
