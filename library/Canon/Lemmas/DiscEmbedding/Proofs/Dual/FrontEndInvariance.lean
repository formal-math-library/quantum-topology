/-
The counts of discs and spheres follow regular homotopies of tube families.
-/
import Canon.Lemmas.DiscEmbedding.Dual.RegularHomotopy
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndCounts

/-!
# The counts of a tube family under regular homotopies

A regular homotopy of a thickened disc fixes a neighbourhood of the rim and keeps the open disc
in the interior, and one of a sphere stays in the interior.  So the intersection numbers of the
discs and spheres of a tube family in general position, and their self-intersection numbers, do
not change when all of them move by regular homotopies.

## Main results

* `DiscEmbedding.IsRegularHomotopicOn.exists_discMotion`: the motion of a disc.
* `DiscEmbedding.intersectionNumber_discSphere_eq_of_homotopic`: a disc and a sphere.
* `DiscEmbedding.intersectionNumber_discs_eq_of_homotopic`: two discs of a family.
* `DiscEmbedding.selfIntersectionNumber_disc_eq_of_homotopic`: one disc of a family.
* `DiscEmbedding.intersectionNumber_spheres_eq_of_homotopic`: two spheres.
* `DiscEmbedding.selfIntersectionNumber_sphere_eq_of_homotopic`: one sphere.
-/

open Set Function Filter Metric Module Topology OpenPartialHomeomorph
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- A regular homotopy of a thickened disc is a motion which takes only the rim to the
boundary. -/
theorem IsRegularHomotopicOn.exists_discMotion {f f' : Plane → M} {F : Plane × Plane → M}
    (h : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) f f')
    (hF : Manifold.IsNormalThickening f F) : ∃ H K, IsDiscMotion f f' H K := by
  obtain ⟨H, K, hK, hKb, hH, -, h0, h1, hfix, hb⟩ := h
  refine ⟨H, K, hK, hKb, hH, h0, h1, hfix, fun t x hx hbd => ?_⟩
  have hni : ¬(𝓡∂ 4).IsInteriorPoint (H (t, x)) :=
    disjoint_right.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)) hbd
  refine (hF.mem_boundary_iff x hx 0).1 ?_
  rw [hF.apply_zero x hx, ← hb t x hx (Or.inl hni)]
  exact hbd

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- A regular homotopy of a sphere in the interior stays in the interior. -/
theorem IsRegularHomotopicOn.exists_sphereMotion {g g' : TwoSphere → M}
    (h : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ g g')
    (hg : ∀ x, g x ∈ (𝓡∂ 4).interior M) :
    ∃ H : ℝ × TwoSphere → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 4) ∞ H ∧
      (∀ x, H (0, x) = g x) ∧ (∀ x, H (1, x) = g' x) ∧ ∀ p, H p ∈ (𝓡∂ 4).interior M := by
  obtain ⟨H, K, -, -, hH, -, h0, h1, -, hb⟩ := h
  rw [univ_prod_univ, contMDiffOn_univ] at hH
  refine ⟨H, hH, h0, h1, fun p => ?_⟩
  by_contra hp
  exact hp (by rw [show H p = g p.2 from hb p.1 p.2 (mem_univ _) (Or.inl hp)]; exact hg _)

/-- Simple crossings are transverse in the coordinate of the open disc. -/
theorem HasSimpleCrossings.transverse_discMap {α β : Type*} {f : α → Plane → M}
    {g : β → TwoSphere → M} (hc : HasSimpleCrossings f g) {a : α} {F : Plane × Plane → M}
    (hF : Manifold.IsNormalThickening (f a) F) (b : β) :
    Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f a ∘ univUnitBall) (g b) := fun x y he =>
  (surjective_sumDeriv_univUnitBall_iff hF).2
    (hc.transverse ((a, univUnitBall x), (b, y))
      ⟨ball_subset_closedBall (univUnitBall_mem_ball x), he⟩)

/-- Two members of a generic family of thickened discs are transverse in the coordinates of the
open discs. -/
theorem IsGenericFamilyOn.transverse_discMaps {α : Type*} {f : α → Plane → M}
    (hf : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) {a c : α} (hac : a ≠ c)
    {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening (f a) F)
    (hF' : Manifold.IsNormalThickening (f c) F') :
    Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f a ∘ univUnitBall) (f c ∘ univUnitBall) :=
  fun x y he => surjective_sumDeriv_discMap hF hF'
    (hf.transverse a _ (ball_subset_closedBall (univUnitBall_mem_ball x)) c _
      (ball_subset_closedBall (univUnitBall_mem_ball y)) (fun h => hac (Prod.ext_iff.1 h).1) he)

omit [IsManifold (𝓡∂ 4) ∞ M] in
/-- Two members of a generic family of spheres are transverse. -/
theorem IsGenericFamilyOn.transverse_spheres {β : Type*} {g : β → TwoSphere → M}
    (hg : IsGenericFamilyOn (𝓡 2) g univ) {a c : β} (hac : a ≠ c) :
    Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g a) (g c) :=
  fun x y he => hg.transverse a x (mem_univ _) c y (mem_univ _)
    (fun h => hac (Prod.ext_iff.1 h).1) he

variable [T2Space M]

/-- **A disc and a sphere keep their intersection number under regular homotopies.** -/
theorem intersectionNumber_discSphere_eq_of_homotopic (o : Manifold.Orientation (𝓡∂ 4) M)
    {f f' : Plane → M} {F F' : Plane × Plane → M} (hF : Manifold.IsNormalThickening f F)
    (hF' : Manifold.IsNormalThickening f' F')
    (hf : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) f f')
    {g g' : TwoSphere → M} {G : TwoSphere × Plane → M} (hG : IsSphereTube G)
    (hgG : ∀ x, G (x, 0) = g x) (hg : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ g g')
    (htr₀ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f ∘ univUnitBall) g)
    (htr₁ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f' ∘ univUnitBall) g') :
    Manifold.intersectionNumber (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2) o
        (f ∘ univUnitBall) g =
      Manifold.intersectionNumber (Manifold.Orientation.euclidean 2) (Manifold.sphereOrientation 2)
        o (f' ∘ univUnitBall) g' := by
  obtain ⟨H, K, hH⟩ := hf.exists_discMotion hF
  obtain ⟨Hg, hHg, hg0, hg1, hint⟩ := hg.exists_sphereMotion fun x => hgG x ▸ hG.mem_interior _
  obtain rfl : (fun x => Hg (0, x)) = g := funext hg0
  obtain rfl : (fun x => Hg (1, x)) = g' := funext hg1
  exact hH.intersectionNumber_sphere_eq hF' hG hHg (fun b => (hgG b).symm) hint o htr₀ htr₁

/-- **Two discs of a family keep their intersection number under regular homotopies.** -/
theorem intersectionNumber_discs_eq_of_homotopic {ι κ : Type*}
    (o : Manifold.Orientation (𝓡∂ 4) M) {f f' : ι → Plane → M}
    {F F' : ι → Plane × Plane → M} {g g' : κ → TwoSphere → M}
    {G G' : κ → TwoSphere × Plane → M} (h : IsTubeFamily f F g G) (h' : IsTubeFamily f' F' g' G')
    (hf : ∀ i, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f i) (f' i))
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hgen' : IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1)) {a c : ι} (hac : a ≠ c) :
    Manifold.intersectionNumber (Manifold.Orientation.euclidean 2)
        (Manifold.Orientation.euclidean 2) o (f a ∘ univUnitBall) (f c ∘ univUnitBall) =
      Manifold.intersectionNumber (Manifold.Orientation.euclidean 2)
        (Manifold.Orientation.euclidean 2) o (f' a ∘ univUnitBall) (f' c ∘ univUnitBall) := by
  obtain ⟨H, K, hH⟩ := (hf a).exists_discMotion (h.disc a)
  obtain ⟨He, Ke, hHe⟩ := (hf c).exists_discMotion (h.disc c)
  exact hH.intersectionNumber_disc_eq (h'.disc a) hHe (h.disc c)
    (fun x hx y hy he => hac (h.rim a x hx c y hy he).1) o
    (hgen.transverse_discMaps hac (h.disc a) (h.disc c))
    (hgen'.transverse_discMaps hac (h'.disc a) (h'.disc c))

/-- **A disc of a family keeps its self-intersection number under regular homotopies** which
rescale its thickening near the rim. -/
theorem selfIntersectionNumber_disc_eq_of_homotopic {ι κ : Type*}
    (o : Manifold.Orientation (𝓡∂ 4) M) {f f' : ι → Plane → M}
    {F F' : ι → Plane × Plane → M} {g g' : κ → TwoSphere → M}
    {G G' : κ → TwoSphere × Plane → M} (h : IsTubeFamily f F g G) (h' : IsTubeFamily f' F' g' G')
    (hf : ∀ i, IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) (closedBall 0 1) (ball 0 1) (f i) (f' i))
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1))
    (hgen' : IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1)) (a : ι)
    (hres : IsRescaledNearRim (F a) (F' a)) :
    Manifold.selfIntersectionNumber (Manifold.Orientation.euclidean 2) o (f a ∘ univUnitBall) =
      Manifold.selfIntersectionNumber (Manifold.Orientation.euclidean 2) o
        (f' a ∘ univUnitBall) := by
  obtain ⟨H, K, hH⟩ := (hf a).exists_discMotion (h.disc a)
  exact hH.selfIntersectionNumber_eq (h.disc a) (h'.disc a) hres
    (fun x hx y hy he => (h.rim a x hx a y hy he).2) o
    (fun x hx y hy hne he => hgen.transverse a x (ball_subset_closedBall hx) a y
      (ball_subset_closedBall hy) (fun e => hne (Prod.ext_iff.1 e).2) he)
    (fun x hx y hy hne he => hgen'.transverse a x (ball_subset_closedBall hx) a y
      (ball_subset_closedBall hy) (fun e => hne (Prod.ext_iff.1 e).2) he)

/-- **Two spheres keep their intersection number under regular homotopies.** -/
theorem intersectionNumber_spheres_eq_of_homotopic (o : Manifold.Orientation (𝓡∂ 4) M)
    {g g' e e' : TwoSphere → M} {G G' E : TwoSphere × Plane → M} (hG : IsSphereTube G)
    (hgG : ∀ x, G (x, 0) = g x) (hG' : IsSphereTube G') (hgG' : ∀ x, G' (x, 0) = g' x)
    (hE : IsSphereTube E) (heE : ∀ x, E (x, 0) = e x)
    (hg : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ g g')
    (he : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ e e')
    (htr₀ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) g e)
    (htr₁ : Manifold.Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) g' e') :
    Manifold.intersectionNumber (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2) o
        g e =
      Manifold.intersectionNumber (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2) o
        g' e' := by
  obtain ⟨H, hH, h0, h1, -⟩ := hg.exists_sphereMotion fun x => hgG x ▸ hG.mem_interior _
  obtain ⟨He, hHe, he0, he1, -⟩ := he.exists_sphereMotion fun x => heE x ▸ hE.mem_interior _
  obtain rfl : (fun x => H (0, x)) = g := funext h0
  obtain rfl : (fun x => H (1, x)) = g' := funext h1
  obtain rfl : (fun x => He (0, x)) = e := funext he0
  obtain rfl : (fun x => He (1, x)) = e' := funext he1
  exact Manifold.intersectionNumber_eq_of_homotopic_cores_of_compactSpace
    (isLocalDiffeomorph_sphereTube hG') (isLocalDiffeomorph_sphereTube hE) hH hHe
    (fun a => (hgG' a).symm) (fun b => (heE b).symm) htr₀ htr₁

/-- **A sphere keeps its self-intersection number under regular homotopies.** -/
theorem selfIntersectionNumber_sphere_eq_of_homotopic (o : Manifold.Orientation (𝓡∂ 4) M)
    {g g' : TwoSphere → M} {G G' : TwoSphere × Plane → M} (hG : IsSphereTube G)
    (hgG : ∀ x, G (x, 0) = g x) (hG' : IsSphereTube G') (hgG' : ∀ x, G' (x, 0) = g' x)
    (hg : IsRegularHomotopicOn (𝓡 2) (𝓡∂ 4) univ univ g g')
    (htr₀ : ∀ x y, x ≠ y → g x = g y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) g g x y))
    (htr₁ : ∀ x y, x ≠ y → g' x = g' y →
      Surjective (Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) g' g' x y)) :
    Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o g =
      Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o g' := by
  obtain ⟨H, hH, h0, h1, -⟩ := hg.exists_sphereMotion fun x => hgG x ▸ hG.mem_interior _
  obtain rfl : (fun x => G (x, 0)) = g := funext hgG
  obtain rfl : (fun x => G' (x, 0)) = g' := funext hgG'
  have hdim : finrank ℝ Plane + finrank ℝ Plane = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hS : ∀ b : TwoSphere, b ∈ interior (univ : Set TwoSphere) := fun b => by simp
  refine Manifold.selfIntersectionNumber_eq_of_homotopic_cores (G₀ := G) (G₁ := G')
    (oA := Manifold.sphereOrientation 2) (LA := univ) (K := univ) ?_ ?_
    (isLocalDiffeomorph_sphereTube hG) (isLocalDiffeomorph_sphereTube hG') hH
    isCompact_univ (fun _ b hb => absurd (mem_univ b) hb) h0 h1 isCompact_univ
    (fun a b _ _ => ⟨hS a, hS b⟩) (fun a b _ _ => ⟨hS a, hS b⟩) ?_ ?_
    (Eventually.of_forall fun _ _ _ a b _ => ⟨hS a, hS b⟩)
    (Eventually.of_forall fun _ _ _ a b _ => ⟨hS a, hS b⟩)
    (σ := id) continuousAt_id rfl (fun u => ⟨1, one_pos, (one_smul ℝ u).symm⟩)
    (Eventually.of_forall fun _ _ a b _ => ⟨hS b, hS a⟩)
  · exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).ge
  · rw [finrank_euclideanSpace_fin]
    exact even_two
  · intro a b hab he
    exact (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero
      (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2) o
      (f := fun a => G (a, 0)) (g := fun a => G (a, 0)) hdim he).1 (htr₀ a b hab he)
  · intro a b hab he
    exact (Manifold.surjective_sumDeriv_iff_intersectionSign_ne_zero
      (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2) o
      (f := fun a => G' (a, 0)) (g := fun a => G' (a, 0)) hdim he).1 (htr₁ a b hab he)

end DiscEmbedding
