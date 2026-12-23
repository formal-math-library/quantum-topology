import Canon.Bridge.Proofs.Hyperbolic.Rigidity
import Canon.Lemmas.Hyperbolic.GeometricConvergence
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FillingVolume
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset

/-!
# Fillings along long slopes converge geometrically

Along parameters of a deformation family that tend to zero, the holonomy groups of completed
structures converge geometrically to the group of the complete structure: every element is the
limit of its holonomies, and a limit of holonomies comes from elements that move one point
boundedly, of which there are only finitely many. By rigidity the group of any structure on such a
filling is a conjugate of the holonomy group, so with suitable base points the fillings converge
geometrically to the cusped manifold.

## Main results

* `Canon.DeformedEnd.IsDeformationFamily.tendsto_holonomy`
* `Canon.DeformedEnd.IsDeformationFamily.mem_of_tendsto_holonomy`
* `Hyperbolic.CompleteStructure.exists_convergesGeometrically_filling`
-/

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd.IsDeformationFamily

open UpperHalfSpace3

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h H : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {U : Set (ι → ℂ)}
  {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
  {T : (ι → ℂ) → ι → ℂ} {u : ℕ → ι → ℂ}

/-- Along parameters tending to zero the developing maps tend to the identity. -/
theorem tendsto_developingMap (hF : IsDeformationFamily g τ H U F k T)
    (hu : Tendsto u atTop (𝓝 0)) (p : UpperHalfSpace3) :
    Tendsto (fun n => (F (u n)).developingMap p) atTop (𝓝 p) :=
  Metric.tendsto_nhds.2 fun _ hδ =>
    hu.eventually ((hF.eventually_dist_developingMap_lt isCompact_singleton hδ).mono
      fun _ hv => hv p rfl)

/-- Along parameters tending to zero the holonomy of an element tends to the element. -/
theorem tendsto_holonomy (hF : IsDeformationFamily g τ H U F k T)
    (hu : Tendsto u atTop (𝓝 0)) (γ : Γ) (p : UpperHalfSpace3) :
    Tendsto (fun n => (F (u n)).holonomy γ p) atTop (𝓝 (γ.1 p)) := by
  refine tendsto_of_tendsto_of_dist (hF.tendsto_developingMap hu (γ.1 p)) ?_
  have h0 : Tendsto (fun n => dist ((F (u n)).developingMap p) p) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (hF.tendsto_developingMap hu p)
  refine h0.congr fun n => ?_
  rw [show γ.1 p = γ • p from rfl, (F (u n)).map_smul, IsometryEquiv.dist_eq]

variable [Finite ι]

/-- A limit of elements of the holonomy groups of completed structures whose parameters tend to
zero is an element of the group. -/
theorem mem_of_tendsto_holonomy (hF : IsDeformationFamily g τ H U F k T)
    (hD : IsCuspData Γ g h m l τ) (hu : Tendsto u atTop (𝓝 0))
    (hE : ∀ n, IsDevelopedEnds g τ H (F (u n)) (k (u n)) (T (u n)) (u n))
    {e : ℕ → UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} (he : ∀ n, e n ∈ (F (u n)).holonomy.range)
    {f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hlim : ∀ q, Tendsto (fun n => e n q) atTop (𝓝 (f q))) : f ∈ Γ := by
  have := (F 0).isUniformizingGroup.properlyDiscontinuous
  set p : UpperHalfSpace3 := default
  set z := f p
  set K := closedBall p 2 ∪ closedBall z 2
  have hnear : ∀ᶠ n in atTop, ∀ q ∈ K, dist ((F (u n)).developingMap q) q < 1 / 4 :=
    hu.eventually (hF.eventually_dist_developingMap_lt
      ((isCompact_closedBall p 2).union (isCompact_closedBall z 2)) (by norm_num))
  have hclose : ∀ᶠ n in atTop, dist (e n p) z < 1 :=
    Metric.tendsto_nhds.1 (hlim p) 1 one_pos
  set S := {γ : Γ | ((fun x => γ • x) '' closedBall p 2 ∩ closedBall z 2).Nonempty}
  have hS : S.Finite :=
    finite_disjoint_inter_image (isCompact_closedBall p 2) (isCompact_closedBall z 2)
  -- each limiting element is the holonomy of one of finitely many
  have key : ∀ᶠ n in atTop, ∃ γ ∈ S, e n = (F (u n)).holonomy γ := by
    filter_upwards [hnear, hclose] with n hn hn'
    set D := F (u n)
    obtain ⟨q₀, hq₀, hq₀'⟩ := mem_image_ball_of_dist_lt D.isLocalHomeomorph (x := p) one_pos
      fun q hq => hn q (.inl (closedBall_subset_closedBall (by norm_num) hq))
    obtain ⟨q₁, hq₁, hq₁'⟩ := mem_image_ball_of_dist_lt D.isLocalHomeomorph (x := e n p) one_pos
      fun q hq => hn q (.inr (mem_closedBall.2
        ((dist_triangle q (e n p) z).trans (by linarith [mem_closedBall.1 hq]))))
    obtain ⟨δ, hδ⟩ := he n
    obtain ⟨γ, hγ⟩ := (hE n).exists_smul_eq_of_holonomy_developingMap hD (p := q₁) (q := q₀)
      (δ := δ) (by rw [hq₀', hq₁', hδ])
    refine ⟨γ, ⟨q₁, ⟨q₀, mem_closedBall.2 (by linarith [mem_ball.1 hq₀]), hγ⟩,
      mem_closedBall.2 ((dist_triangle q₁ (e n p) z).trans (by linarith [mem_ball.1 hq₁]))⟩, ?_⟩
    have hfix : D.holonomy (δ⁻¹ * γ) (D.developingMap q₀) = D.developingMap q₀ := by
      rw [map_mul, map_inv, IsometryEquiv.mul_apply, ← D.map_smul, hγ, hq₁', hq₀', ← hδ]
      exact (D.holonomy δ).symm_apply_apply _
    have h1 := (hE n).holonomy_eq_one_of_apply_eq hD hfix
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact hδ.symm.trans h1
  obtain ⟨γ, -, hγ⟩ : ∃ γ ∈ S, ∃ᶠ n in atTop, e n = (F (u n)).holonomy γ := by
    by_contra! hcon
    obtain ⟨n, ⟨γ, hγS, hγ⟩, hn⟩ :=
      (key.and ((eventually_all_finite hS).2 fun γ hγ => hcon γ hγ)).exists
    exact hn γ hγS hγ
  have hfγ : f = γ.1 := IsometryEquiv.ext fun q =>
    tendsto_nhds_unique_of_frequently_eq (hlim q) (hF.tendsto_holonomy hu γ q)
      (hγ.mono fun n hn => by rw [hn])
  exact hfγ ▸ γ.2

end Canon.DeformedEnd.IsDeformationFamily

namespace Hyperbolic.CompleteStructure

open Canon.UpperHalfSpace3 (hyperbolicMeasure toIsometryEquiv)

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

section Family

variable {ι : Type*} [Finite ι] {g : ι → SL(2, ℂ)} {h H : ι → ℝ} {m l : ι → otherGroup S.Γ}
  {τ : ι → ℂ}
  {U : Set (ι → ℂ)} {F : (ι → ℂ) → Canon.HyperbolicDevelopingPair (otherGroup S.Γ)}
  {k : (ι → ℂ) → ι → SL(2, ℂ)} {T : (ι → ℂ) → ι → ℂ}

/-- Groups of isometries corresponding to the holonomy groups of completed structures whose
parameters tend to zero converge geometrically to the group of the structure. -/
theorem isGeometricLimit_holonomy
    (hF : Canon.DeformedEnd.IsDeformationFamily g τ H U F k T)
    (hD : Canon.IsCuspData (otherGroup S.Γ) g h m l τ) {u : ℕ → ι → ℂ}
    (hu : Tendsto u atTop (𝓝 0))
    (hE : ∀ n, Canon.DeformedEnd.IsDevelopedEnds g τ H (F (u n)) (k (u n)) (T (u n)) (u n))
    {G : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hG : ∀ n, otherGroup (G n) = (F (u n)).holonomy.range) : IsGeometricLimit G S.Γ := by
  refine ⟨fun γ hγ => ?_, fun j δ γ hj hδ hlim => ?_⟩
  · have hmem : ∀ n, ∃ δ ∈ G n,
        isometryGroupEquiv δ = (F (u n)).holonomy (otherGroupEquiv S.Γ ⟨γ, hγ⟩) := fun n =>
      Subgroup.mem_map.1 (show (F (u n)).holonomy _ ∈ otherGroup (G n) from
        hG n ▸ ⟨_, rfl⟩)
    choose δ hδG hδ using hmem
    refine ⟨δ, hδG, fun p => ?_⟩
    have h := hF.tendsto_holonomy hu (otherGroupEquiv S.Γ ⟨γ, hγ⟩) (UpperHalfSpace.toOther p)
    rw [← UpperHalfSpace.toOther.toHomeomorph.isInducing.tendsto_nhds_iff.symm]
    refine (h.congr fun n => ?_).trans_eq ?_
    · show _ = UpperHalfSpace.toOther (δ n p)
      rw [← isometryGroupEquiv_apply, hδ]
    · show _ = 𝓝 (UpperHalfSpace.toOther (γ p))
      rw [show (otherGroupEquiv S.Γ ⟨γ, hγ⟩).1 = isometryGroupEquiv γ from rfl,
        isometryGroupEquiv_apply]
  · have hmem : isometryGroupEquiv γ ∈ otherGroup S.Γ := by
      refine hF.mem_of_tendsto_holonomy hD (hu.comp hj.tendsto_atTop) (fun n => hE (j n))
        (e := fun n => isometryGroupEquiv (δ n)) (fun n => ?_) fun q => ?_
      · show isometryGroupEquiv (δ n) ∈ (F (u (j n))).holonomy.range
        rw [← hG (j n)]
        exact Subgroup.mem_map_of_mem _ (hδ n)
      · obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
        simp only [isometryGroupEquiv_apply]
        exact (UpperHalfSpace.toOther.continuous.tendsto _).comp (hlim p)
    exact (Subgroup.mem_map_iff_mem isometryGroupEquiv.injective).1 hmem

end Family

variable {ι M : Type} [Finite ι] [TopologicalSpace M] {g : ι → SL(2, ℂ)} {h : ι → ℝ} {a b : ι → ℂ}
  {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
  {e : ι → Canon.Torus → M}

/-- Fillings of a truncation whose coefficients eventually avoid every finite set have, from some
index on, complete structures, and with any such structures they converge geometrically to the
cusped structure, for suitable base points. -/
theorem exists_convergesGeometrically_filling
    (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    (hlift : ∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    {d : ℕ → ι → Canon.PrimitiveSurgeryCoefficient}
    (hd : ∀ E : ι → Finset (ℤ × ℤ), ∀ᶠ n in atTop, ∀ i pq, d n i = some pq → pq.1 ∉ E i)
    (N : ℕ → Type) [∀ n, TopologicalSpace (N n)]
    (hN : ∀ n, Canon.IsDehnFillingWithPrimitiveCoefficients e (d n) (N n))
    {Y : ℕ → Type*} [∀ n, TopologicalSpace (Y n)]
    (φ : ∀ n, Y n ≃ₜ Canon.manifoldInterior 3 (N n)) :
    ∃ n₀ : ℕ, (∀ n, Nonempty (CompleteStructure (Y (n₀ + n)))) ∧
      ∀ (S' : ∀ n, CompleteStructure (Y (n₀ + n))) (x : X),
        ∃ x' : ∀ n, Y (n₀ + n), ConvergesGeometrically S' x' S x := by
  have := Fintype.ofFinite ι
  obtain ⟨-, s, -, hs, hsf, -, -⟩ := H.exists_interior_volume hlift
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖) fun i =>
    (mul_div_cancel₀ _ (norm_ne_zero_iff.2 (H.meridian_ne_zero i))).ge
  obtain ⟨H₀, U, F, k, T, hF, hfill⟩ := H.exists_deformationFamily_fillings hlift
  set V := {u : ι → ℂ |
    Canon.DeformedEnd.IsDevelopedEnds H.meridianFrame (fun i => a i / b i) H₀ (F u) (k u) (T u) u →
      ∀ s', IsFundamentalDomain (F u).holonomy.range s' hyperbolicMeasure →
        hyperbolicMeasure s' ≠ ⊤}
  have hV : V ∈ 𝓝 (0 : ι → ℂ) := by
    filter_upwards [hF.eventually_measure_near hD hs hsf one_pos] with u hu hE s' hs'
    exact (hu hE s' hs').1
  -- the parameters that complete a filling
  let A : ℕ → Set (ι → ℂ) := fun n => {u | u ∈ V ∧
    Canon.DeformedEnd.IsDevelopedEnds H.meridianFrame (fun i => a i / b i) H₀ (F u) (k u) (T u) u ∧
      Canon.IsUniformizingGroup (F u).holonomy.range (Canon.manifoldInterior 3 (N n)) ∧
      Canon.IsOrientableManifold 3 (Canon.manifoldInterior 3 (N n))}
  obtain ⟨E, hE⟩ := hfill V hV
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hd E)
  have hA : ∀ n, (A (n₀ + n)).Nonempty := fun n => by
    obtain ⟨u, hu, hu'⟩ := hE _ (hn₀ _ (Nat.le_add_right _ _)) _ (hN (n₀ + n))
    exact ⟨u, hu, hu'⟩
  have hpick : ∀ n, ∃ u ∈ A (n₀ + n), dist u 0 < infDist 0 (A (n₀ + n)) + 1 / ((n : ℝ) + 1) :=
    fun n => by
      obtain ⟨u, hu, hlt⟩ := (infDist_lt_iff (x := (0 : ι → ℂ)) (hA n)).1
        (lt_add_of_pos_right (infDist 0 (A (n₀ + n))) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      exact ⟨u, hu, by rwa [dist_comm]⟩
  choose u huA huclose using hpick
  have hu : Tendsto u atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨E', hE'⟩ := hfill (V ∩ ball 0 (δ / 2))
      (inter_mem hV (ball_mem_nhds _ (half_pos hδ)))
    filter_upwards [(tendsto_add_atTop_nat n₀).eventually (hd E'),
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (half_pos hδ)] with n hn hn'
    obtain ⟨v, ⟨hvV, hv⟩, hv'⟩ := hE' _ (by rwa [Nat.add_comm] at hn) _ (hN (n₀ + n))
    have h1 : infDist 0 (A (n₀ + n)) ≤ δ / 2 :=
      (infDist_le_dist_of_mem (show v ∈ A (n₀ + n) from ⟨hvV, hv'⟩)).trans
        (by rw [dist_comm]; exact (mem_ball.1 hv).le)
    linarith [huclose n]
  choose hVu hEu hunif horient using huA
  have hnice : ∀ n, ∃ R : CompleteStructure (Y (n₀ + n)),
      otherGroup R.Γ = (F (u n)).holonomy.range ∧ R.volume < ⊤ ∧
        Canon.IsOrientableManifold 3 (Y (n₀ + n)) := fun n => by
    obtain ⟨R, hR⟩ := exists_otherGroup_eq ((hunif n).congr (φ (n₀ + n)).symm)
    refine ⟨R, hR, ?_, (horient n).of_homeomorph (φ (n₀ + n)).symm⟩
    obtain ⟨s', -, hs'⟩ := R.isUniformizingGroup.exists_isFundamentalDomain
    rw [R.volume_eq_hyperbolicMeasure hs']
    exact (hVu n (hEu n) s' (hR ▸ hs')).lt_top
  choose R hRΓ hRvol hRor using hnice
  refine ⟨n₀, fun n => ⟨R n⟩, fun S' x => ?_⟩
  have hconj : ∀ n, ∃ c : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      (R n).Γ = (S' n).Γ.map (MulAut.conj c).toMonoidHom := fun n =>
    (S' n).exists_map_conj_eq (R n) (hRor n)
      ((R n).volume_lt_top_of_isOrientableManifold (S' n) (hRor n) (hRvol n))
  choose c hc using hconj
  obtain ⟨p, hp⟩ := S.proj_surj x
  refine ⟨fun n => (S' n).proj ((c n)⁻¹ p),
    convergesGeometrically_of_isGeometricLimit c p hp (fun n => rfl) ?_⟩
  exact isGeometricLimit_holonomy hF hD hu hEu fun n => hc n ▸ hRΓ n

end Hyperbolic.CompleteStructure

end
