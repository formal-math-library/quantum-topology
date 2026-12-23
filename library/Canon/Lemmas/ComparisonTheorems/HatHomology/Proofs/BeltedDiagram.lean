/-
Lemmas only: the belted diagram of the knot of a link, and its groups.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltGrading
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedGroups
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.BeltedPlaced
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Degrees.GridSymmetry
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.TowerCounts
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual

/-!
# The belted diagram of a link

A link with `m + 1` components becomes a knot in the connected sum of `m` copies of `S² × S¹`.  Its
belted diagram is the torus diagram of a grid of the link with `m` tubes, each from one basepoint to
another and with one belt.  A generator is a state of the grid with a set of belts, and the signed
hat differential counts the rectangles of the grid without an `O` in every copy.  So the groups of
the knot are products of the tilde groups of the grid.

## Main results

* `ComparisonTheorems.HatHomology.BeltTower.exists_isBeltedCount`: the signed hat complex.
* `ComparisonTheorems.HatHomology.exists_belted`: a diagram of the knot and its groups.
-/

noncomputable section

open Set Filter Topology Equiv Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Grid
  FloerAnalysis.BP FurtherNotions.KnotFloer FurtherNotions.SignedKnotFloer FarFloer.Signs
open FarFloer.Based (BasedDiagram Systems hatSigned)
open Grid (EmptyRectB SignAssignment)
open Module (finrank)
open scoped ENNReal Manifold ContDiff

namespace ComparisonTheorems.HatHomology

variable {n : ℕ} {G : Grid.Diagram n} {hn : n ≠ 0} {E R : PointedDiagram} {z : Finset R.Surface}
  {f : OpenPartialHomeomorph (torusDiagram G hn).Surface E.Surface}

/-- **The signed hat complex of a grid with tubes and belts** counts the rectangles of the grid in
copies. -/
theorem BeltTower.exists_isBeltedCount (T : BeltTower E R (z : Set R.Surface)) (hf : IsTubeSum f)
    (hz : (z : Set R.Surface) = range fun i => T.surface (f (squareCentre n i (G.X i))))
    (hR : ¬ (R.genus = 2 ∧ R.k = 1)) (A : AnalyticData R) :
    ∃ gen : Perm (Fin n) × Finset (Fin T.belts) ≃ ↥(univ : Set R.Generator),
      ∀ {P}, A.HoldsForGenericPath P → ∃ J, P J ∧
        ∀ (o : Systems (toBasedData A)) (N : GradedPart (toBasedDiagram R) z), N.gens.Nonempty →
          N.gens = univ ∧ ∃ (c : ℤ × ℤ) (σ : Finset (Fin T.belts) → EmptyRectB n → ℤˣ),
            (∀ x e, N.maslov (gen (x, e)).1 = G.maslov x + (c.1 - e.card) ∧
              N.alexander (gen (x, e)).1 = G.totalAlexander x + (c.2 - e.card)) ∧
            IsBeltedCount G gen T.height (fun e => (c.1 - e.card, c.2 - e.card)) σ
              (hatSigned o J) := by
  obtain ⟨e, he⟩ := hf.exists_equiv
  set e₀ : Perm (Fin n) ≃ E.Generator := (gridGenerators n).trans e
  have he₀ : ∀ x, IsImage (D := torusDiagram G hn) f (gridGenerators n x) (e₀ x) := fun x => he _
  obtain ⟨cell, hcell, hX⟩ := T.exists_cell hf fun i => hz.ge (mem_range_self i)
  have H := T.hasGridClasses hf hz hR he₀ hcell hX
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine ⟨((e₀.prodCongr (Equiv.refl _)).trans T.gen).trans (Equiv.Set.univ _).symm,
    fun {P} hP => ?_⟩
  obtain ⟨J, hJ, ⟨hPJ, hreg⟩, hσ⟩ := H.exists_signs A
    (FarFloer.Based.NearlySymmetricData.HoldsForGenericPath.and
      (A := (toBasedData A).toNearlySymmetricData) hP
      ((toBasedData A).holdsForGenericPath_isHatRegular (p := 3) hp ENNReal.ofNat_ne_top))
  refine ⟨J, hPJ, fun o N hN => ?_⟩
  have hsum : ∀ g : E.Surface → ℤ, ∑ p ∈ z, g (T.surface.symm p) =
      ∑ p ∈ blackPoints G, g (f p) := fun g => by
    classical
    have hsrc : ∀ p ∈ blackPoints G, p ∈ f.source := fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact hf.openSquare_subset_source (p := (i, G.X i)) (G.O_ne_X i)
        (squareCentre_mem_openSquare i (G.X i))
    refine (Finset.sum_nbij (fun p => T.surface (f p)) (fun p hp => ?_) (fun p hp q hq h => ?_)
      (fun q hq => ?_) fun p _ => by rw [T.surface.symm_apply_apply]).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_coe.1 (hz.ge ⟨i, rfl⟩)
    · exact f.injOn (hsrc p hp) (hsrc q hq) (T.surface.injective h)
    · obtain ⟨i, rfl⟩ := hz.le hq
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩
  obtain ⟨hgens, c, hc⟩ := T.exists_gradings subset_rfl N hN
    (M := fun t => G.maslov (e₀.symm t)) (A := fun t => G.totalAlexander (e₀.symm t))
    fun t t' => by
      have him : ∀ t, IsImage (D := torusDiagram G hn) f (gridGenerators n (e₀.symm t)) t :=
        fun t => by simpa only [e₀.apply_symm_apply] using he₀ (e₀.symm t)
      obtain ⟨g, hg, hgw, hgA⟩ := hf.exists_hasClass_of_grid (him t) (him t')
      exact ⟨g, hg, hgw, (hsum g).trans hgA⟩
  obtain ⟨σ, hsq, hcount⟩ := hσ o
  have hgr : ∀ x e, N.maslov (T.gen (e₀ x, e)) = G.maslov x + (c.1 - e.card) ∧
      N.alexander (T.gen (e₀ x, e)) = G.totalAlexander x + (c.2 - e.card) := fun x e => by
    simpa only [e₀.symm_apply_apply] using hc (e₀ x) e
  refine ⟨hgens, c, σ, hgr, ⟨fun v => ?_, fun x y a => ?_, fun x y a b hab hne => ?_, hsq⟩⟩
  · exact LinearMap.congr_fun (hatSigned_comp_self_of_isHatRegular (A := toBasedData A)
      (T.isAdmissible hf hz hR) hp ENNReal.ofNat_ne_top o hJ hreg) v
  · exact (FarFloer.Sutured.hatSigned_single o J _ _).trans (hcount a x y)
  · obtain ⟨φ, F, hF, hμ⟩ := exists_isFreeDomain_of_signedCount_ne_zero (o := o) hJ
      (x := T.gen (e₀ x, a)) (y := T.gen (e₀ y, b)) fun h =>
        hne ((FarFloer.Sutured.hatSigned_single o J _ _).trans h)
    obtain ⟨h1, h2⟩ := N.sub_eq (hgens ▸ mem_univ _) hμ hF.isDomain
    rw [Finset.sum_eq_zero fun m _ => hF.apply_w m] at h1 h2
    have h3 : 0 ≤ ∑ p ∈ z, F p := Finset.sum_nonneg fun p hp => hF.nonneg p (T.subset_offCurves hp)
    obtain ⟨h4, h5⟩ := hgr x a
    obtain ⟨h6, h7⟩ := hgr y b
    refine ⟨(H.eq_or_height_lt x y a b φ F hF).resolve_left hab.symm, by linarith, ?_⟩
    have h8 : ∑ p ∈ z, F p ≠ 0 := fun h => hab.symm (H.eq_of_apply_X x y a b φ F hF fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun p hp => hF.nonneg p (T.subset_offCurves hp)).1 h _
        (Finset.mem_coe.1 (hz.ge ⟨i, (hX i).symm⟩)))
    have h9 := lt_of_le_of_ne h3 h8.symm
    dsimp only
    linarith

/-- The transpose of a grid diagram has the same tilde groups. -/
theorem nonempty_tildeGroup_transpose_addEquiv (G : Grid.Diagram n) (S : SignAssignment n)
    (b : ℤ × ℤ) : Nonempty (tildeGroup G.transpose S b ≃+ tildeGroup G S b) := by
  choose u hu using G.comp_surjective
  obtain ⟨u', h⟩ := exists_nonempty_hatGroup_transpose_addEquiv G S ⟨u, hu⟩
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card G.Component + r = n :=
    ⟨n - Fintype.card G.Component, Nat.add_sub_of_le (by
      simpa using Fintype.card_le_of_surjective _ G.comp_surjective)⟩
  obtain ⟨e₁⟩ := nonempty_tildeGroup_addEquiv_copiedGroup G S ⟨u, hu⟩ hr b
  obtain ⟨e₂⟩ := nonempty_tildeGroup_addEquiv_copiedGroup G.transpose S u'
    ((Fintype.card_congr G.exists_equiv_component_transpose.choose) ▸ hr) b
  exact ⟨e₂.trans ((AddEquiv.piCongrRight fun s => (h _).some.symm).trans e₁.symm)⟩

/-- A graded part without generators has no homology. -/
theorem GradedPart.finrank_group_eq_zero {D : BasedDiagram} {y : Finset D.Surface}
    (N : GradedPart D y) (hN : N.gens = ∅) {A : FarFloer.Based.AnalyticData D} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (U : Set ℤ)
    (m : ℤ) : finrank ℤ (N.group o J U m) = 0 := by
  have : IsEmpty ↥(N.levels U) := ⟨fun x => (hN ▸ x.2.1 : x.1.1 ∈ (∅ : Set D.Generator))⟩
  exact Module.finrank_zero_of_subsingleton

/-- **The belted diagram of a link.**  The knot that a link with `m + 1` components becomes in a
connected sum has an admissible diagram with `n` pairs of basepoints, `n` being the size of a grid
of the link.  If the ranks of its groups add up to `2 ^ (m + (n - 1))`, the groups of one level are
products of the tilde groups of the grid over the sets of belts, up to a shift, and the shift of the
Maslov grading is the greatest degree of the groups for all levels. -/
theorem exists_belted {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {Y : Type}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
    (hG : G.Presents L) (S : SignAssignment n)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) :
    ∃ (_ : CompactSpace Y) (_ : ConnectedSpace Y) (Q : BP.MarkedDiagram),
      Q.1.k = n ∧ Q.1.IsAdmissible ∧ IsPlacedAlong (M := ⟨Y, o.toOther⟩) K Q ∧
      ∃ A : FarFloer.Based.AnalyticData (toBasedDiagram Q.1), ∀ {P}, A.HoldsForGenericPath P →
        ∃ J, P J ∧ ∀ (o' : Systems A) (N : GradedPart (toBasedDiagram Q.1) Q.2),
          ∑ᶠ d, finrank ℤ (N.group o' J univ d) = 2 ^ (m + (n - 1)) →
          ∃ c : ℤ × ℤ, (∀ b : ℤ × ℤ, Nonempty (N.group o' J {b.2 + c.2} (b.1 + c.1) ≃+
              ∀ s : Finset (Fin m), tildeGroup G S (b + ((s.card : ℤ), (s.card : ℤ))))) ∧
            finrank ℤ (N.group o' J univ c.1) ≠ 0 ∧
            ∀ d, c.1 < d → finrank ℤ (N.group o' J univ d) = 0 := by
  have hn : 2 ≤ n := by
    obtain ⟨start, -⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 hG
    exact G.two_le_of_column (start 0)
  obtain ⟨hY, hY', E, R, z, F, T, hF, rfl, hk, hz, hR⟩ := exists_belted_tower (by omega) hG hK
  have hR' : ¬ (R.genus = 2 ∧ R.k = 1) := fun h => by omega
  obtain ⟨A⟩ := Diag.nonempty_analyticData R
  obtain ⟨gen, hgen⟩ := T.exists_isBeltedCount hF hz hR' A
  refine ⟨hY, hY', ⟨R, z⟩, hk, T.isAdmissible hF hz hR', hR, toBasedData A, fun hP => ?_⟩
  obtain ⟨J, hJ, h⟩ := hgen hP
  refine ⟨J, hJ, fun o' N hr => ?_⟩
  obtain ⟨hN, c, σ, hgr, hD⟩ := h o' N (nonempty_iff_ne_empty.2 fun hN =>
    pow_ne_zero _ two_ne_zero (hr.symm.trans
      (finsum_eq_zero_of_forall_eq_zero fun d => N.finrank_group_eq_zero hN o' J univ d)))
  obtain ⟨h₁, h₂⟩ := groups_of_isBeltedCount hn S N hD hN (fun x e => (hgr x e).1)
    (fun x e => (hgr x e).2) hr
  exact ⟨c, fun b => ⟨(h₁ b).some.trans (AddEquiv.piCongrRight fun s =>
    (nonempty_tildeGroup_transpose_addEquiv G S _).some)⟩, h₂⟩

end ComparisonTheorems.HatHomology
