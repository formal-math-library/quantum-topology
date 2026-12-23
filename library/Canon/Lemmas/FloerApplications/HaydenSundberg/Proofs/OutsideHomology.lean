/-
The outside of a tower domain is connected without first homology.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.DomainHomology
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.TowerDomain
import Canon.Lemmas.FloerApplications.HaydenSundberg.RadialLayers
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.CellComplement
import Canon.Lemmas.SingularHomology.ZerothHomologyMap

/-!
# The outside of a tower domain

The outside of a tower domain has three pieces, each swept radially onto a set of directions: one
at the sphere, onto the whole sphere; one in the middle, onto the outer slab `g < 2`; one inside,
onto the inner slab `e < 2`.  They overlap in the two columns `h < 1` and `k < 1`.  If the inner
slab has no first homology, no two components of the middle column lie in one component of it and
each of its components meets the column, then by Mayer-Vietoris the outside has no first homology
as soon as the first homology of the two columns generates that of the outer slab.

## Main results

* `FarFloer.HaydenSundberg.surjective_homology_one_union`;
* `FarFloer.HaydenSundberg.exists_homotopyEquiv_dir`;
* `FarFloer.HaydenSundberg.IsTowerPair.outside_homology`;
* `FarFloer.HaydenSundberg.IsTowerPair.domain_homology_of_slices`.
-/

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FarFloer.HaydenSundberg

open SingularHomology
open SimplyConnectedFour.Forms (H₂)

/-- The four-dimensional Euclidean space, in which the ball lies. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first integral homology functor. -/
private abbrev F₁ : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))

/-- A set of directions. -/
private abbrev dirs (F : E4 → ℝ) (c : ℝ) : Set E4 :=
  sphere (0 : E4) 1 ∩ {u | F u < c}

/-- An inclusion inducing an injection on path components induces one on zeroth homology. -/
theorem injective_homology_zero_inclusion {S : Type} [TopologicalSpace S] {K W : Set S}
    (hKW : K ⊆ W) (hj : ∀ x ∈ K, ∀ y ∈ K, JoinedIn W x y → JoinedIn K x y) :
    Function.Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (subspaceInclusion hKW)).hom := by
  let ι : C(K, W) := ⟨Set.inclusion hKW, continuous_inclusion hKW⟩
  let φ : ZerothHomotopy K → ZerothHomotopy W :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (ι x))
      fun _ _ p => ZerothHomotopy.sound (p.map ι.continuous)
  have hφ : Function.Injective φ := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨p⟩ : Joined (ι x) (ι y) := Quotient.exact hab
    exact Quotient.sound ((hj x x.2 y y.2 ((joinedIn_iff_joined (hKW x.2) (hKW y.2)).2 ⟨p⟩)
      ).joined_subtype)
  intro z z' hz
  have key := mapDomain_singularHomologyZeroLinearEquiv_map (ModuleCat.of ℤ (ULift.{0} ℤ)) ι
    id φ fun _ => rfl
  exact (singularHomologyZeroLinearEquiv _ K).injective (Finsupp.mapDomain_injective hφ
    ((key z).symm.trans ((congrArg (fun w => Finsupp.mapDomain id
      (singularHomologyZeroLinearEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) W w)) hz).trans (key z'))))

/-- If an open set has no first homology and no two path components of its overlap with another
lie in one of its own, the first homology of the other maps onto that of the union. -/
theorem surjective_homology_one_union {S : Type} [TopologicalSpace S] {A B : Set S}
    (hA : IsOpen A) (hB : IsOpen B) (hA₁ : Subsingleton (F₁.obj (TopCat.of A)))
    (hj : ∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, JoinedIn A x y → JoinedIn (A ∩ B) x y) :
    Function.Surjective (F₁.map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B))).hom := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : Mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A))) :=
    (ModuleCat.mono_iff_injective _).2 (injective_homology_zero_inclusion _ hj)
  have hδ : unionMayerVietorisδ R A B hA hB 0 = 0 := by
    rw [← cancel_mono (((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj R).map
      (subspaceInclusion (inter_subset_left : A ∩ B ⊆ A))), zero_comp]
    simpa using congrArg (fun φ => CategoryStruct.comp φ biprod.fst)
      (unionMayerVietorisδ_comp_lift R A B hA hB 0)
  have := (unionMayerVietoris_exact₃ R A B hA hB 0).epi_f hδ
  have he : biprod.desc (F₁.map (subspaceInclusion (subset_union_left : A ⊆ A ∪ B)))
      (-F₁.map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B))) =
      biprod.snd ≫ (-F₁.map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B))) := by
    apply biprod.hom_ext'
    · exact (@ModuleCat.isZero_of_subsingleton ℤ _ _ hA₁).eq_of_src _ _
    · rw [biprod.inr_desc, biprod.inr_snd_assoc]
  have : Epi (biprod.snd ≫ (-F₁.map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B))) :
      F₁.obj (TopCat.of A) ⊞ F₁.obj (TopCat.of B) ⟶ F₁.obj (TopCat.of ↥(A ∪ B))) :=
    he ▸ this
  intro y
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).1 (epi_of_epi (biprod.snd :
    F₁.obj (TopCat.of A) ⊞ F₁.obj (TopCat.of B) ⟶ F₁.obj (TopCat.of B))
    (-F₁.map (subspaceInclusion (subset_union_right : B ⊆ A ∪ B)))) y
  exact ⟨-x, by rw [← hx]; simp⟩

/-- A set that misses the centre and is swept radially onto the radius `ρ` over the set `D` of
directions is homotopy equivalent to `D` by taking the direction. -/
theorem exists_homotopyEquiv_dir {W D : Set E4} {ρ : ℝ} (hρ : 0 < ρ)
    (hD : D ⊆ sphere (0 : E4) 1) (hW : ∀ y ∈ W, y ≠ 0 ∧ sliceDir y ∈ D ∧
      ∀ s ∈ uIcc ‖y‖ ρ, s • sliceDir y ∈ W) (hlift : ∀ u ∈ D, ρ • u ∈ W) :
    ∃ e : ContinuousMap.HomotopyEquiv W D, ∀ y, (e.toFun y : E4) = sliceDir y := by
  have hc : Continuous fun y : W => sliceDir y.1 := by
    exact ((continuous_norm.comp continuous_subtype_val).inv₀ fun y : W =>
      norm_ne_zero_iff.2 (hW y y.2).1).smul continuous_subtype_val
  let i : C(W, D) := ⟨fun y => ⟨sliceDir y.1, (hW y y.2).2.1⟩, hc.subtype_mk _⟩
  let r : C(D, W) := ⟨fun u => ⟨ρ • u.1, hlift u u.2⟩, by fun_prop⟩
  have hmem : ∀ (s : I) (y : W),
      ((1 - (s : ℝ)) * ρ + s * ‖(y : E4)‖) • sliceDir y.1 ∈ W := fun s y => by
    refine (hW y y.2).2.2 _ ?_
    rw [uIcc_comm, ← segment_eq_uIcc]
    exact ⟨1 - s, s, by linarith [s.2.2], s.2.1, by ring, by simp⟩
  refine ⟨⟨i, r, ⟨?_⟩, ?_⟩, fun y => rfl⟩
  · exact
      { toFun := fun p : I × W => ⟨_, hmem p.1 p.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.smul (f := fun p : I × W =>
            (1 - (p.1 : ℝ)) * ρ + p.1 * ‖(p.2 : E4)‖) ?_ (hc.comp continuous_snd)) _
          fun_prop
        map_zero_left := fun y => Subtype.ext (by simp [i, r])
        map_one_left := fun y => Subtype.ext (by
          simp [sliceDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hW y y.2).1)]) }
  · rw [show i.comp r = ContinuousMap.id D from ContinuousMap.ext fun u => Subtype.ext (by
      show sliceDir (ρ • (u : E4)) = u
      rw [sliceDir_smul hρ, sliceDir_of_norm (mem_sphere_zero_iff_norm.1 (hD u.2))])]

/-- Points of a radial piece are joined in it as soon as their directions are joined. -/
theorem joinedIn_of_homotopyEquiv_dir {W D : Set E4} (e : ContinuousMap.HomotopyEquiv W D)
    (he : ∀ y, (e.toFun y : E4) = sliceDir y) {x y : E4} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : JoinedIn D (sliceDir x) (sliceDir y)) : JoinedIn W x y := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨p⟩ : Joined (e.toFun ⟨x, hx⟩) (e.toFun ⟨y, hy⟩) := by
    have h := hxy.joined_subtype
    rwa [show e.toFun ⟨x, hx⟩ = ⟨sliceDir x, hxy.source_mem⟩ from Subtype.ext (he _),
      show e.toFun ⟨y, hy⟩ = ⟨sliceDir y, hxy.target_mem⟩ from Subtype.ext (he _)]
  exact (joinedIn_iff_joined hx hy).2
    ⟨(H.evalAt ⟨x, hx⟩).symm.trans ((p.map e.invFun.continuous).trans (H.evalAt ⟨y, hy⟩))⟩

/-- The part of the outside of `f` at the radii in `J`. -/
private abbrev piece (f : E4 → ℝ) (J : Set ℝ) : Set E4 :=
  {y | f y < 0 ∧ ‖y‖ ∈ J}

/-- A piece of the outside is its set of directions when each of its points can slide along its
ray to the radius `ρ` without leaving the outside. -/
private theorem exists_homotopyEquiv_piece (f : E4 → ℝ) {J : Set ℝ} (hJ : J.OrdConnected)
    {D : Set E4} (hD : D ⊆ sphere (0 : E4) 1) {ρ : ℝ} (hρ : 0 < ρ) (hρJ : ρ ∈ J)
    (hsweep : ∀ y ∈ piece f J, y ≠ 0 ∧ sliceDir y ∈ D ∧
      ∀ s ∈ uIcc ‖y‖ ρ, f (s • sliceDir y) < 0)
    (hlift : ∀ u ∈ D, f (ρ • u) < 0) :
    ∃ e : ContinuousMap.HomotopyEquiv (piece f J) D, ∀ y, (e.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_dir hρ hD (fun y hy => ?_) fun u hu => ⟨hlift u hu, ?_⟩
  · obtain ⟨h0, hd, hs⟩ := hsweep y hy
    refine ⟨h0, hd, fun s hs' => ⟨hs s hs', ?_⟩⟩
    have : 0 < s := (lt_min (norm_pos_iff.2 h0) hρ).trans_le hs'.1
    rw [(norm_smul_mem_sphere (hD hd) this).1]
    exact hJ.uIcc_subset hy.2 hρJ hs'
  · rw [(norm_smul_mem_sphere (hD hu) hρ).1]
    exact hρJ

namespace IsTowerPair

variable {δ : ℝ} {e e' k k' g g' h : E4 → ℝ} {χ χ' ψ ψ' : E4 → E4}
  (H : IsTowerPair δ e e' k k' g g' h χ χ' ψ ψ')

include H in
/-- The two functions of the outer slab are below `2` on the same directions. -/
theorem lt_two_iff {u : E4} (hu : ‖u‖ = 1) : g u < 2 ↔ k u < 2 := by
  simpa only [not_le] using
    not_congr (H.two_le_blend_middle_iff hu (t := 0) le_rfl zero_le_one).2

include H in
/-- The middle column lies in the outer slab. -/
theorem column_subset_outer : dirs k 1 ⊆ dirs g 2 := fun u ⟨hu, hk⟩ =>
  ⟨hu, (H.lt_two_iff (mem_sphere_zero_iff_norm.1 hu)).2 (by linarith [show k u < 1 from hk])⟩

include H in
/-- The outer column lies in the outer slab. -/
theorem top_column_subset_outer : dirs h 1 ⊆ dirs g 2 := fun u ⟨hu, hh⟩ => by
  have hh : h u < 1 := hh
  obtain ⟨hg, -⟩ := H.top u (mem_sphere_zero_iff_norm.1 hu) (Or.inr (Or.inr (by linarith [H.pos])))
  exact ⟨hu, show g u < 2 by linarith⟩

include H in
/-- Below the radius `0.7` the outside is cut out of `e` by the profile. -/
theorem towerFun_neg_iff_deep {y : E4} (h₀ : 3/10 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 70/100) :
    towerFun e k g h y < 0 ↔ e (sliceDir y) < towerLevel ‖y‖ := by
  rw [towerFun_eq h₀, towerMix_deep (by linarith), sub_neg]
  rcases le_total ‖y‖ (65/100) with h₂ | h₂
  · rw [sliceStep_eq_zero (by norm_num) h₂, blend_zero]
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  have h0 := H.one_le_blend_inner_iff hu (t := 0) le_rfl zero_le_one
  rw [blend_zero] at h0
  rw [towerLevel_column_middle (by linarith) h₁, ← not_le, ← not_le, h0,
    H.one_le_blend_inner_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)]

include H in
/-- Between the radii `0.64` and `0.78` the outside is cut out of `k` by the profile. -/
theorem towerFun_neg_iff_middle {y : E4} (h₀ : 64/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 78/100) :
    towerFun e k g h y < 0 ↔ k (sliceDir y) < towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rw [towerFun_eq (by linarith), sub_neg]
  rcases le_total ‖y‖ (70/100) with h₂ | h₂
  · rw [towerMix_deep (by linarith), towerLevel_column_middle h₀ h₂, ← not_le, ← not_le,
      H.one_le_blend_inner_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)]
  rw [towerMix_middle (by linarith) (by linarith)]
  rcases le_total ‖y‖ (73/100) with h₃ | h₃
  · rw [sliceStep_eq_zero (by norm_num) h₃, blend_zero]
  rw [towerLevel_slab_outer (by linarith) h₁, ← not_le, ← not_le]
  obtain ⟨ha, hb⟩ := H.two_le_blend_middle_iff hu (sliceStep_nonneg (73/100) (77/100) ‖y‖)
    (sliceStep_le_one _ _ _)
  rw [ha, hb]

include H in
/-- Between the radii `0.72` and `0.88` the outside is cut out of `g` by the profile. -/
theorem towerFun_neg_iff_slab {y : E4} (h₀ : 72/100 ≤ ‖y‖) (h₁ : ‖y‖ ≤ 88/100) :
    towerFun e k g h y < 0 ↔ g (sliceDir y) < towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rcases le_total ‖y‖ (78/100) with h₂ | h₂
  · rw [H.towerFun_neg_iff_middle (by linarith) h₂, towerLevel_slab_outer h₀ h₂, H.lt_two_iff hu]
  rw [towerFun_eq (by linarith), towerMix_shallow (by linarith), sub_neg]
  rcases le_total ‖y‖ (81/100) with h₃ | h₃
  · rw [sliceStep_eq_zero (by norm_num) h₃, blend_zero]
  have h0 := H.one_le_blend_outer_iff hu (t := 0) le_rfl zero_le_one
  rw [blend_zero] at h0
  rw [towerLevel_column_outer (by linarith) h₁, ← not_le, ← not_le, h0,
    H.one_le_blend_outer_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)]

include H in
/-- From the radius `0.8` on the outside is cut out of `h` by the profile. -/
theorem towerFun_neg_iff_outer {y : E4} (h₀ : 80/100 ≤ ‖y‖) :
    towerFun e k g h y < 0 ↔ h (sliceDir y) < towerLevel ‖y‖ := by
  have hu := norm_sliceDir (norm_pos_iff.1 (show 0 < ‖y‖ by linarith))
  rw [towerFun_eq (by linarith), towerMix_shallow (by linarith), sub_neg]
  rcases le_total ‖y‖ (88/100) with h₁ | h₁
  · rw [towerLevel_column_outer h₀ h₁, ← not_le, ← not_le,
      H.one_le_blend_outer_iff hu (sliceStep_nonneg _ _ _) (sliceStep_le_one _ _ _)]
  · rw [sliceStep_eq_one (by norm_num) (by linarith), blend_one]

/-- The radial point has this radius and direction. -/
private theorem norm_smul_sliceDir {y : E4} (hy : y ≠ 0) {s : ℝ} (hs : 0 < s) :
    ‖s • sliceDir y‖ = s ∧ sliceDir (s • sliceDir y) = sliceDir y :=
  norm_smul_mem_sphere (mem_sphere_zero_iff_norm.2 (norm_sliceDir hy)) hs

include H in
/-- The outer piece is the sphere, up to homotopy. -/
theorem exists_homotopyEquiv_top :
    ∃ eq : ContinuousMap.HomotopyEquiv (piece (towerFun e k g h) (Ioi (80/100)))
        (sphere (0 : E4) 1), ∀ y, (eq.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_piece _ ordConnected_Ioi subset_rfl (ρ := 1) one_pos (by norm_num)
    (fun y ⟨hy, hr⟩ => ?_) fun u hu => ?_
  · have hr : 80/100 < ‖y‖ := hr
    have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨h0, mem_sphere_zero_iff_norm.2 (norm_sliceDir h0), fun s hs => ?_⟩
    have hsr : 80/100 < s := by
      rcases mem_uIcc.1 hs with h' | h' <;> linarith [h'.1]
    obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
    rw [H.towerFun_neg_iff_outer (hn.ge.trans' hsr.le), hn, hd]
    have hh := (H.towerFun_neg_iff_outer hr.le).1 hy
    rcases mem_uIcc.1 hs with ⟨h', -⟩ | ⟨h', -⟩
    · exact hh.trans_le (towerLevel_mono_outer hr.le h')
    · rw [towerLevel_outer (by linarith)]
      exact (H.range _ (norm_sliceDir h0) h (by simp)).2
  · rw [one_smul]
    exact H.towerFun_outer (by rw [mem_sphere_zero_iff_norm.1 hu]; norm_num)

include H in
/-- The middle piece is the outer slab, up to homotopy. -/
theorem exists_homotopyEquiv_middle :
    ∃ eq : ContinuousMap.HomotopyEquiv (piece (towerFun e k g h) (Ioo (64/100) (88/100)))
        (dirs g 2), ∀ y, (eq.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_piece _ ordConnected_Ioo inter_subset_left (ρ := 75/100)
    (by norm_num) (by norm_num) (fun y ⟨hy, hr₀, hr₁⟩ => ?_) fun u ⟨hu, hg⟩ => ?_
  · have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have hu := norm_sliceDir h0
    have hk : ‖y‖ ≤ 78/100 → k (sliceDir y) < towerLevel ‖y‖ := fun h' =>
      (H.towerFun_neg_iff_middle hr₀.le h').1 hy
    have hg : g (sliceDir y) < 2 := by
      rcases le_total ‖y‖ (78/100) with h' | h'
      · exact (H.lt_two_iff hu).2 ((hk h').trans_le (towerLevel_le_two (by linarith)))
      · exact ((H.towerFun_neg_iff_slab (by linarith) hr₁.le).1 hy).trans_le
          (towerLevel_le_two hr₁.le)
    refine ⟨h0, ⟨mem_sphere_zero_iff_norm.2 hu, hg⟩, fun s hs => ?_⟩
    rcases mem_uIcc.1 hs with ⟨h', h''⟩ | ⟨h', h''⟩
    · obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
      rw [H.towerFun_neg_iff_middle (by linarith) (by linarith), hn, hd]
      exact (hk (by linarith)).trans_le (towerLevel_mono_middle hr₀.le h' (by linarith))
    · obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
      rw [H.towerFun_neg_iff_slab (by linarith) (by linarith), hn, hd]
      exact ((H.towerFun_neg_iff_slab (by linarith) hr₁.le).1 hy).trans_le
        (towerLevel_anti_shallow (by linarith) h'' hr₁.le)
  · obtain ⟨hn, hd⟩ := norm_smul_mem_sphere hu (show (0 : ℝ) < 75/100 by norm_num)
    rw [H.towerFun_neg_iff_slab (hn.ge.trans' (by norm_num)) (hn.le.trans (by norm_num)), hn,
      show sliceDir ((75/100 : ℝ) • u) = u from hd,
      towerLevel_slab_outer (by norm_num) (by norm_num)]
    exact hg

include H in
/-- The inner piece is the inner slab, up to homotopy. -/
theorem exists_homotopyEquiv_inner :
    ∃ eq : ContinuousMap.HomotopyEquiv (piece (towerFun e k g h) (Iio (70/100)))
        (dirs e 2), ∀ y, (eq.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_piece _ ordConnected_Iio inter_subset_left (ρ := 60/100)
    (by norm_num) (by norm_num) (fun y ⟨hy, hr⟩ => ?_) fun u ⟨hu, he⟩ => ?_
  · have hr : ‖y‖ < 70/100 := hr
    have hr₀ : 55/100 < ‖y‖ := lt_of_not_ge fun h' => (H.towerFun_inner h').not_gt hy
    have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have he := (H.towerFun_neg_iff_deep (by linarith) hr.le).1 hy
    refine ⟨h0, ⟨mem_sphere_zero_iff_norm.2 (norm_sliceDir h0),
      show e (sliceDir y) < 2 from he.trans_le (towerLevel_le_two (by linarith))⟩, fun s hs => ?_⟩
    have hsb : 55/100 < s ∧ s < 70/100 := by
      rcases mem_uIcc.1 hs with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
    obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
    rw [H.towerFun_neg_iff_deep (by linarith [hsb.1]) (by linarith [hsb.2]), hn, hd]
    refine he.trans_le ?_
    rcases mem_uIcc.1 hs with ⟨h', h''⟩ | ⟨h', h''⟩
    · exact towerLevel_mono_inner h' (by linarith)
    · exact towerLevel_anti_deep (by linarith) h'' hr.le
  · obtain ⟨hn, hd⟩ := norm_smul_mem_sphere hu (show (0 : ℝ) < 60/100 by norm_num)
    rw [H.towerFun_neg_iff_deep (hn.ge.trans' (by norm_num)) (hn.le.trans (by norm_num)), hn,
      show sliceDir ((60/100 : ℝ) • u) = u from hd,
      towerLevel_slab_inner (by norm_num) (by norm_num)]
    exact he

include H in
/-- The overlap of the outer two pieces is the outer column, up to homotopy. -/
theorem exists_homotopyEquiv_column_outer :
    ∃ eq : ContinuousMap.HomotopyEquiv (piece (towerFun e k g h) (Ioo (80/100) (88/100)))
        (dirs h 1), ∀ y, (eq.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_piece _ ordConnected_Ioo inter_subset_left (ρ := 84/100)
    (by norm_num) (by norm_num) (fun y ⟨hy, hr₀, hr₁⟩ => ?_) fun u ⟨hu, hh⟩ => ?_
  · have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have hh := (H.towerFun_neg_iff_outer hr₀.le).1 hy
    rw [towerLevel_column_outer hr₀.le hr₁.le] at hh
    refine ⟨h0, ⟨mem_sphere_zero_iff_norm.2 (norm_sliceDir h0), hh⟩, fun s hs => ?_⟩
    have hsb : 80/100 < s ∧ s < 88/100 := by
      rcases mem_uIcc.1 hs with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
    obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
    rwa [H.towerFun_neg_iff_outer (hn.ge.trans' hsb.1.le), hn, hd,
      towerLevel_column_outer hsb.1.le hsb.2.le]
  · obtain ⟨hn, hd⟩ := norm_smul_mem_sphere hu (show (0 : ℝ) < 84/100 by norm_num)
    rw [H.towerFun_neg_iff_outer (hn.ge.trans' (by norm_num)), hn,
      show sliceDir ((84/100 : ℝ) • u) = u from hd,
      towerLevel_column_outer (by norm_num) (by norm_num)]
    exact hh

include H in
/-- The overlap of the inner two pieces is the middle column, up to homotopy. -/
theorem exists_homotopyEquiv_column_middle :
    ∃ eq : ContinuousMap.HomotopyEquiv (piece (towerFun e k g h) (Ioo (64/100) (70/100)))
        (dirs k 1), ∀ y, (eq.toFun y : E4) = sliceDir y := by
  refine exists_homotopyEquiv_piece _ ordConnected_Ioo inter_subset_left (ρ := 67/100)
    (by norm_num) (by norm_num) (fun y ⟨hy, hr₀, hr₁⟩ => ?_) fun u ⟨hu, hk⟩ => ?_
  · have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
    have hk := (H.towerFun_neg_iff_middle hr₀.le (by linarith)).1 hy
    rw [towerLevel_column_middle hr₀.le hr₁.le] at hk
    refine ⟨h0, ⟨mem_sphere_zero_iff_norm.2 (norm_sliceDir h0), hk⟩, fun s hs => ?_⟩
    have hsb : 64/100 < s ∧ s < 70/100 := by
      rcases mem_uIcc.1 hs with h' | h' <;> constructor <;> linarith [h'.1, h'.2]
    obtain ⟨hn, hd⟩ := norm_smul_sliceDir h0 (s := s) (by linarith)
    rwa [H.towerFun_neg_iff_middle (hn.ge.trans' hsb.1.le) (by linarith [hsb.2]), hn, hd,
      towerLevel_column_middle hsb.1.le hsb.2.le]
  · obtain ⟨hn, hd⟩ := norm_smul_mem_sphere hu (show (0 : ℝ) < 67/100 by norm_num)
    rw [H.towerFun_neg_iff_middle (hn.ge.trans' (by norm_num)) (hn.le.trans (by norm_num)), hn,
      show sliceDir ((67/100 : ℝ) • u) = u from hd,
      towerLevel_column_middle (by norm_num) (by norm_num)]
    exact hk

include H in
/-- **The outside of a tower domain is connected without first homology**: the outer slab and
column are connected, the inner slab has no first homology, each of its components holds exactly
one of the middle column, and the two columns generate the first homology of the outer slab. -/
theorem outside_homology [PathConnectedSpace (dirs h 1)] [PathConnectedSpace (dirs g 2)]
    (he₁ : Subsingleton (F₁.obj (TopCat.of (dirs e 2))))
    (hπ : ∀ u ∈ dirs k 1, ∀ v ∈ dirs k 1, JoinedIn (dirs e 2) u v → JoinedIn (dirs k 1) u v)
    (hmeet : ∀ u ∈ dirs e 2, ∃ v ∈ dirs k 1, JoinedIn (dirs e 2) u v)
    (hgen : ∀ x, ∃ a b, (F₁.map (subspaceInclusion H.top_column_subset_outer)).hom a +
      (F₁.map (subspaceInclusion H.column_subset_outer)).hom b = x) :
    PathConnectedSpace {y | towerFun e k g h y < 0} ∧
      Subsingleton (F₁.obj (TopCat.of {y | towerFun e k g h y < 0})) := by
  let f := towerFun e k g h
  let A := piece f (Ioi (80/100))
  let M := piece f (Ioo (64/100) (88/100))
  let B := piece f (Iio (70/100))
  let P := piece f (Ioo (80/100) (88/100))
  let Q := piece f (Ioo (64/100) (70/100))
  obtain ⟨eA, -⟩ := H.exists_homotopyEquiv_top
  obtain ⟨eM, heM⟩ := H.exists_homotopyEquiv_middle
  obtain ⟨eB, heB⟩ := H.exists_homotopyEquiv_inner
  obtain ⟨eP, heP⟩ := H.exists_homotopyEquiv_column_outer
  obtain ⟨eQ, heQ⟩ := H.exists_homotopyEquiv_column_middle
  have hf : Continuous f := H.contDiff_towerFun.continuous
  have hopen : ∀ J : Set ℝ, IsOpen J → IsOpen (piece f J) := fun J hJ =>
    (isOpen_lt hf continuous_const).inter (hJ.preimage continuous_norm)
  have hPA : P ⊆ A := fun y hy => ⟨hy.1, hy.2.1⟩
  have hPM : P ⊆ M := fun y hy => ⟨hy.1, lt_trans (by norm_num) hy.2.1, hy.2.2⟩
  have hQB : Q ⊆ B := fun y hy => ⟨hy.1, hy.2.2⟩
  have hQM : Q ⊆ M := fun y hy => ⟨hy.1, hy.2.1, hy.2.2.trans (by norm_num)⟩
  have hAM : A ∩ M = P := Subset.antisymm (fun y hy => ⟨hy.1.1, hy.1.2, hy.2.2.2⟩)
    fun y hy => ⟨hPA hy, hPM hy⟩
  have hBAM : B ∩ (A ∪ M) = Q := Subset.antisymm
    (fun y ⟨⟨hy, hr⟩, hy'⟩ => hy'.elim
      (fun h' => absurd (mem_Ioi.1 h'.2) (by linarith [mem_Iio.1 hr]))
      fun h' => ⟨hy, h'.2.1, hr⟩)
    fun y hy => ⟨hQB hy, Or.inr (hQM hy)⟩
  have hall : B ∪ (A ∪ M) = {y | f y < 0} :=
    Subset.antisymm (union_subset (fun _ h' => h'.1) (union_subset (fun _ h' => h'.1)
      fun _ h' => h'.1)) fun y hy => by
      by_cases h₁ : ‖y‖ < 70/100
      · exact Or.inl ⟨hy, h₁⟩
      · by_cases h₂ : ‖y‖ < 88/100
        · exact Or.inr (Or.inr ⟨hy, lt_of_lt_of_le (by norm_num) (not_lt.1 h₁), h₂⟩)
        · exact Or.inr (Or.inl ⟨hy, lt_of_lt_of_le (by norm_num) (not_lt.1 h₂)⟩)
  have hS : SimplyConnectedSpace (sphere (0 : E4) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace A := eA.pathConnectedSpace
  have : PathConnectedSpace M := eM.pathConnectedSpace
  have : PathConnectedSpace P := eP.pathConnectedSpace
  have hPc : IsPathConnected P := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hA₁ : Subsingleton (F₁.obj (TopCat.of A)) := by
    have : Subsingleton (F₁.obj (TopCat.of (sphere (0 : E4) 1))) :=
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv
    exact (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eA).injective.subsingleton
  have hB₁ : Subsingleton (F₁.obj (TopCat.of B)) :=
    (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eB).injective.subsingleton
  refine ⟨?_, ?_⟩
  · rw [← isPathConnected_iff_pathConnectedSpace]
    have hsub : A ∪ M ⊆ {y | f y < 0} := union_subset (fun _ h' => h'.1) fun _ h' => h'.1
    have hAMc : IsPathConnected (A ∪ M) :=
      (isPathConnected_iff_pathConnectedSpace.2 inferInstance).union
        (isPathConnected_iff_pathConnectedSpace.2 inferInstance)
        (by rw [hAM]; exact hPc.nonempty)
    obtain ⟨p, hp, hjp⟩ := hAMc
    refine ⟨p, hsub hp, fun {y} hy => ?_⟩
    rw [← hall] at hy
    rcases hy with hy | hy
    · obtain ⟨v, hv, huv⟩ := hmeet _ (heB ⟨y, hy⟩ ▸ (eB.toFun ⟨y, hy⟩).2)
      have hvQ : (67/100 : ℝ) • v ∈ Q := by
        obtain ⟨hn, hd⟩ := norm_smul_mem_sphere hv.1 (show (0 : ℝ) < 67/100 by norm_num)
        refine ⟨?_, ?_⟩
        · show f _ < 0
          rw [H.towerFun_neg_iff_middle (hn.ge.trans' (by norm_num)) (hn.le.trans (by norm_num)),
            hn, show sliceDir ((67/100 : ℝ) • v) = v from hd,
            towerLevel_column_middle (by norm_num) (by norm_num)]
          exact hv.2
        · rw [hn]
          norm_num
      have hjy : JoinedIn B y ((67/100 : ℝ) • v) :=
        joinedIn_of_homotopyEquiv_dir eB heB hy (hQB hvQ) (by
          rwa [show sliceDir ((67/100 : ℝ) • v) = v from
            (norm_smul_mem_sphere hv.1 (by norm_num)).2])
      exact ((hjp (Or.inr (hQM hvQ))).mono hsub).trans
        (hjy.symm.mono fun _ h' => h'.1)
    · exact (hjp hy).mono hsub
  -- the middle piece maps onto the first homology of the outside
  have s₁ := surjective_homology_one_union (hopen _ isOpen_Ioi) (hopen _ isOpen_Ioo) hA₁
    (fun x hx y hy _ => by rw [hAM] at hx hy ⊢; exact hPc.joinedIn x hx y hy)
  have s₂ := surjective_homology_one_union (hopen _ isOpen_Iio)
    ((hopen _ isOpen_Ioi).union (hopen _ isOpen_Ioo)) hB₁ (fun x hx y hy hxy => by
      rw [show piece f (Iio (70/100)) ∩ (piece f (Ioi (80/100)) ∪
        piece f (Ioo (64/100) (88/100))) = Q from hBAM] at hx hy ⊢
      refine joinedIn_of_homotopyEquiv_dir eQ heQ hx hy (hπ _ (heQ ⟨x, hx⟩ ▸ (eQ.toFun ⟨x, hx⟩).2)
        _ (heQ ⟨y, hy⟩ ▸ (eQ.toFun ⟨y, hy⟩).2) ?_)
      obtain ⟨p⟩ := hxy.joined_subtype
      have hp : JoinedIn (dirs e 2) (eB.toFun _ : E4) (eB.toFun _) :=
        (joinedIn_iff_joined (eB.toFun _).2 (eB.toFun _).2).2 ⟨p.map eB.toFun.continuous⟩
      rwa [heB, heB] at hp)
  rw [← hall]
  refine subsingleton_of_forall_eq 0 fun w => ?_
  obtain ⟨v, rfl⟩ := s₂ w
  obtain ⟨z, rfl⟩ := s₁ v
  obtain ⟨a, b, hab⟩ := hgen ((F₁.map (TopCat.ofHom eM.toFun)).hom z)
  obtain ⟨a', rfl⟩ : ∃ a', (F₁.map (TopCat.ofHom eP.toFun)).hom a' = a :=
    (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eP).surjective a
  obtain ⟨b', rfl⟩ : ∃ b', (F₁.map (TopCat.ofHom eQ.toFun)).hom b' = b :=
    (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eQ).surjective b
  have hP : TopCat.ofHom eP.toFun ≫ subspaceInclusion H.top_column_subset_outer =
      subspaceInclusion hPM ≫ TopCat.ofHom eM.toFun := by
    refine TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext ?_)
    show (eP.toFun y : E4) = eM.toFun ⟨y.1, hPM y.2⟩
    rw [heP, heM]
  have hQ : TopCat.ofHom eQ.toFun ≫ subspaceInclusion H.column_subset_outer =
      subspaceInclusion hQM ≫ TopCat.ofHom eM.toFun := by
    refine TopCat.hom_ext (ContinuousMap.ext fun y => Subtype.ext ?_)
    show (eQ.toFun y : E4) = eM.toFun ⟨y.1, hQM y.2⟩
    rw [heQ, heM]
  obtain rfl : (F₁.map (subspaceInclusion hPM)).hom a' + (F₁.map (subspaceInclusion hQM)).hom b' =
      z := (singularHomologyLinearEquivOfHomotopyEquiv _ 1 eM).injective (by
    show (F₁.map (TopCat.ofHom eM.toFun)).hom _ = (F₁.map (TopCat.ofHom eM.toFun)).hom z
    rw [map_add, ← hab, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← Functor.map_comp, hP, hQ])
  have hin : ∀ {X Y : Set E4} (hXY : X ⊆ Y) (hYW : Y ⊆ B ∪ (A ∪ M)) (hXW : X ⊆ B ∪ (A ∪ M)),
      Subsingleton (F₁.obj (TopCat.of Y)) → ∀ c, (F₁.map (subspaceInclusion hXW)).hom c = 0 :=
    fun {X Y} hXY hYW hXW hY c => by
    rw [show subspaceInclusion hXW = subspaceInclusion hXY ≫ subspaceInclusion hYW from rfl,
      Functor.map_comp, ModuleCat.comp_apply,
      Subsingleton.elim ((F₁.map (subspaceInclusion hXY)).hom c) 0, map_zero]
  have hMW : ∀ c, (F₁.map (subspaceInclusion (subset_union_right : A ∪ M ⊆ B ∪ (A ∪ M)))).hom
      ((F₁.map (subspaceInclusion (subset_union_right : M ⊆ A ∪ M))).hom c) =
        (F₁.map (subspaceInclusion ((subset_union_right : M ⊆ A ∪ M).trans
          (subset_union_right : A ∪ M ⊆ B ∪ (A ∪ M))))).hom c := fun c => by
    rw [← ModuleCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hMW, map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  exact (congrArg₂ (· + ·)
    (hin hPA (subset_union_left.trans subset_union_right)
      (fun y hy => Or.inr (Or.inr (hPM hy))) hA₁ a')
    (hin hQB subset_union_left (fun y hy => Or.inr (Or.inr (hQM hy))) hB₁ b')).trans (add_zero 0)

include H in
/-- **The homology hypotheses of the matching from the slices**: a simply connected tower domain
with the slices of `IsTowerPair.outside_homology` has a connected boundary without first homology
and no second homology. -/
theorem domain_homology_of_slices [SimplyConnectedSpace {y | 0 ≤ towerFun e k g h y}]
    [PathConnectedSpace (dirs h 1)] [PathConnectedSpace (dirs g 2)]
    (he₁ : Subsingleton (F₁.obj (TopCat.of (dirs e 2))))
    (hπ : ∀ u ∈ dirs k 1, ∀ v ∈ dirs k 1, JoinedIn (dirs e 2) u v → JoinedIn (dirs k 1) u v)
    (hmeet : ∀ u ∈ dirs e 2, ∃ v ∈ dirs k 1, JoinedIn (dirs e 2) u v)
    (hgen : ∀ x, ∃ a b, (F₁.map (subspaceInclusion H.top_column_subset_outer)).hom a +
      (F₁.map (subspaceInclusion H.column_subset_outer)).hom b = x) :
    ConnectedSpace {y | towerFun e k g h y = 0} ∧
    Subsingleton (F₁.obj (TopCat.of {y | towerFun e k g h y = 0})) ∧
    Subsingleton (H₂ {y | 0 ≤ towerFun e k g h y}) := by
  obtain ⟨_, hV⟩ := H.outside_homology he₁ hπ hmeet hgen
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : E4) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    (f := h) fun y hy => (H.contDiff y (mem_sphere_zero_iff_norm.1 hy) h (by simp)).continuousAt
      |>.continuousWithinAt
  have hu4 := (H.range u (mem_sphere_zero_iff_norm.1 hu) h (by simp)).2
  refine HaydenSundberg.domain_homology H.contDiff_towerFun (fun _ => H.fderiv_towerFun_ne_zero)
    (η := (4 - h u) / 2) (by linarith) (fun y hy => ?_) hV
  have h0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hle : h (sliceDir y) ≤ h u := hmax (mem_sphere_zero_iff_norm.2 (norm_sliceDir h0))
  rw [towerFun_eq (by linarith), towerLevel_outer (by linarith), towerMix_shallow (by linarith),
    sliceStep_eq_one (by norm_num) (by linarith), blend_one]
  linarith

end IsTowerPair

end FarFloer.HaydenSundberg

end
