/-
The group of the slides along the surface of a cut of a target is free.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FlatSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.WalkHom
import Canon.Lemmas.LowDimensionalTopology.Tower.CellTransport
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideComponent
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Slides along the surface of a cut

A slide along crossed edges follows the surface through their middles.  So the closed slides from
one edge have values in a conjugate of the group of a component of the surface, which has edge and
embeds in the group of the target.

## Main results

* `LowDimensionalTopology.Tower.homotopic_refl_of_discsRetreat`: loops null in the space are null in the
  surface.
* `LowDimensionalTopology.Tower.IsTargetCut.isFreeGroup_closure_slideValues`: the group of the slides.
-/

open Set Function Topology unitInterval NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Manifold3 Canon.Chartwise
open LowDimensionalTopology.ListedGroup
open NormalSurfaces.Conjugacy (walkVal labelPoint labelPoint_mem faceSet mem_faceSet faceSet_subset
  convex_faceSet wordGroup mem_tetrahedraSpace)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Null in the space is null in the surface**, when discs retreat into it. -/
theorem homotopic_refl_of_discsRetreat {N : Type*} [TopologicalSpace N] {O S : Set N}
    (hr : DiscsRetreat O S) (ι : C(S, O)) (hι : ∀ x, (ι x : N) = x) {x : S} (γ : Path x x)
    (h : (γ.map ι.continuous).Homotopic (Path.refl (ι x))) : γ.Homotopic (Path.refl x) := by
  refine Canon.homotopic_refl_of_nullhomotopic_circleCurve (hr.nullhomotopic _
    (γ.map ι.continuous).circleCurve (fun z => ?_) ⟨ι x, ?_⟩)
  · obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    simp [Path.circleCurve_exp, hι]
  · convert Canon.homotopic_circleCurve h using 1
    refine ContinuousMap.ext fun z => ?_
    obtain ⟨t, rfl⟩ := Canon.surjective_exp_two_pi z
    simp [Path.circleCurve_exp]

/-- A loop in a component that is null in the space is null in the component. -/
theorem homotopic_refl_of_connectedComponent {M : Type*} [TopologicalSpace M] {a : M}
    {x : connectedComponent a} (γ : Path x x)
    (h : (γ.map continuous_subtype_val).Homotopic (Path.refl (x : M))) :
    γ.Homotopic (Path.refl x) := by
  obtain ⟨F⟩ := h
  have hF : ∀ p, F p ∈ connectedComponent a := fun p => by
    have := (isPreconnected_range F.continuous).subset_connectedComponent
      (x := (x : M)) ⟨(0, 0), by simp⟩ ⟨p, rfl⟩
    rwa [← connectedComponent_eq x.2] at this
  exact ⟨{
    toFun := fun p => ⟨F p, hF p⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun s t ht => Subtype.ext (by simpa using F.prop' s t ht) }⟩

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {y : Fin (tetraList d).length × Fin 10 → ℕ} {s₀ j : ℕ}

/-- **The values of closed slides from one edge generate a free group.** -/
theorem IsTargetCut.isFreeGroup_closure_slideValues (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) (hy : IsTargetCut s₀ j d V y)
    {p₀ : Fin (d.1 + 1) × Fin (d.1 + 1)} (hp₀ : IsCrossed V y p₀.1 p₀.2) :
    IsFreeGroup (Subgroup.closure {g : wordGroup (faceWords d) |
      ∃ l : List (Fin (d.1 + 1) × Fin (d.1 + 1)), l.head? = some p₀ ∧ l.getLast? = some p₀ ∧
        l.IsChain (IsSlide (listFace d) (IsCrossed V y)) ∧
        walkVal (edgeVal d) ((l.map Prod.fst).map Fin.val) = g}) := by
  classical
  obtain ⟨ν, hν⟩ := hy.exists_isEdgeSideChoice
  obtain ⟨V', hV', -, -, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V' = V := funext fun t => funext fun b =>
    Fin.ext ((hV' t b).symm.trans (hy.label t b))
  obtain ⟨hman₂, hbd, -⟩ := exists_flatCollar hspace hman hy.numbers hν
  set S := flatSet V' y
  set T := labelTransport d
  -- the middles of crossed edges
  let mid : Fin (d.1 + 1) × Fin (d.1 + 1) → Fin (d.1 + 1) → ℝ := fun p =>
    (1 / 2 : ℝ) • labelPoint d.1 p.1 + (1 / 2 : ℝ) • labelPoint d.1 p.2
  have hsingle : ∀ t c, placeMap V' t (Pi.single c 1) = labelPoint d.1 (V' t c) := fun t c => by
    funext v
    simp [placeMap, labelPoint, Pi.single_apply, Fin.val_inj, Finset.sum_apply, ite_apply]
  have hmid : ∀ {t : Fin (tetraList d).length} {k : Fin 7} {a b : Fin 4}
      (_ : y (t, k.castLE (by norm_num)) ≠ 0),
      (a ∈ separatedCorners k ↔ b ∉ separatedCorners k) →
      ∃ w : stdSimplex ℝ (Fin 4), ∑ c ∈ separatedCorners k, (w : Fin 4 → ℝ) c = 1 / 2 ∧
        placeMap V' t w = mid (V' t a, V' t b) := by
    intro t k a b hk hab
    refine ⟨⟨(1 / 2 : ℝ) • Pi.single a 1 + (1 / 2 : ℝ) • Pi.single b 1, convex_stdSimplex ℝ (Fin 4)
      (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b) (by norm_num) (by norm_num)
      (by norm_num)⟩, ?_, ?_⟩
    · show ∑ c ∈ separatedCorners k,
        ((1 / 2 : ℝ) • Pi.single a (1 : ℝ) + (1 / 2 : ℝ) • Pi.single b 1 : Fin 4 → ℝ) c = 1 / 2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      by_cases ha : a ∈ separatedCorners k
      · simp [ha, hab.1 ha]
      · simp [ha, show b ∈ separatedCorners k by tauto]
    · show placeMap V' t (_ + _) = _
      simp only [map_add, map_smul, hsingle, mid]
  have hmemS : ∀ {z : Fin (d.1 + 1) → ℝ} {t : Fin (tetraList d).length} {k : Fin 7}
      (_ : y (t, k.castLE (by norm_num)) ≠ 0) {w : stdSimplex ℝ (Fin 4)},
      ∑ c ∈ separatedCorners k, (w : Fin 4 → ℝ) c = 1 / 2 → placeMap V' t w = z →
      ∃ h : z ∈ tetrahedraSpace d, (⟨z, h⟩ : tetrahedraSpace d) ∈ S := by
    intro z t k hk w hw he
    subst he
    refine ⟨hspace ▸ mem_iUnion.2 ⟨t, w, mem_univ _, rfl⟩, ?_⟩
    show _ ∈ flatSet V' y
    obtain ⟨u, v, hv, hu⟩ :=
      mem_iUnion.1 ((hy.mem_placedBand_zero).2 ⟨t, k, hk, w, w.2, hw, rfl⟩)
    exact ⟨u, v, hv, hu⟩
  have hedge : ∀ {p : Fin (d.1 + 1) × Fin (d.1 + 1)}, IsCrossed V' y p.1 p.2 →
      ∃ m : S, (m : tetrahedraSpace d).1 = mid p := by
    rintro ⟨a, b⟩ ⟨t, i, i', rfl, rfl, h2⟩
    obtain ⟨k, hk, hsep⟩ := hy.isCrossed_iff.1 ⟨t, i, i', rfl, rfl, h2⟩
    obtain ⟨w, hw, he⟩ := hmid hk hsep
    obtain ⟨h, hS⟩ := hmemS hk hw he
    exact ⟨⟨_, hS⟩, rfl⟩
  -- the half edge to a middle
  have hhalf : ∀ {p : Fin (d.1 + 1) × Fin (d.1 + 1)} {m : List ℕ}, m ∈ d.2 → (p.1 : ℕ) ∈ m →
      (p.2 : ℕ) ∈ m → ∀ q : I, (1 - (q : ℝ)) • labelPoint d.1 p.1 + (q : ℝ) • mid p ∈
        faceSet d.1 m := fun {p m} hm h₁ h₂ q =>
    convex_faceSet _ _ (labelPoint_mem (Nat.lt_succ_iff.1 p.1.isLt) h₁)
      (convex_faceSet _ _ (labelPoint_mem (Nat.lt_succ_iff.1 p.1.isLt) h₁)
        (labelPoint_mem (Nat.lt_succ_iff.1 p.2.isLt) h₂) (by norm_num) (by norm_num) (by norm_num))
      (sub_nonneg.2 q.2.2) q.2.1 (sub_add_cancel _ _)
  have hα : ∀ {p : Fin (d.1 + 1) × Fin (d.1 + 1)} {m : S} (_ : (m : tetrahedraSpace d).1 = mid p),
      IsCrossed V' y p.1 p.2 → ∃ (h : SameMember d p.1 p.1)
        (α : Path (labelVertex h) (m : tetrahedraSpace d)),
        ∀ q, (α q).1 = (1 - (q : ℝ)) • labelPoint d.1 p.1 + (q : ℝ) • mid p := by
    rintro ⟨a, b⟩ m hm ⟨t, i, i', rfl, rfl, -⟩
    obtain ⟨l, hl, hla, -, hlb⟩ := (listFace_iff_exists hd hy.label
      (a := V' t i) (b := V' t i) (c := V' t i')).2 ⟨t, ⟨i, rfl⟩, ⟨i, rfl⟩, ⟨i', rfl⟩⟩
    exact ⟨⟨Nat.lt_succ_iff.1 (V' t i).isLt, Nat.lt_succ_iff.1 (V' t i).isLt, l, hl, hla, hla⟩,
      { toFun := fun q => ⟨_, faceSet_subset hl (List.Subset.refl l)
          (hhalf (p := (V' t i, V' t i')) hl hla hlb q)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (by simp [labelVertex])
        target' := Subtype.ext (by simp [hm]) }, fun q => rfl⟩
  let c : Fin (d.1 + 1) × Fin (d.1 + 1) → wordGroup (faceWords d) := fun p =>
    if h : IsCrossed V' y p.1 p.2 then
      T.toFun (hα (hedge h).choose_spec h).choose_spec.choose
    else 1
  -- a slide goes along a path in the surface
  have hslide : ∀ l : List (Fin (d.1 + 1) × Fin (d.1 + 1)), ∀ p q, l.head? = some p →
      l.getLast? = some q → l.IsChain (IsSlide (listFace d) (IsCrossed V' y)) →
      ∀ hp : IsCrossed V' y p.1 p.2, ∃ (hq : IsCrossed V' y q.1 q.2)
        (η : Path (hedge hp).choose (hedge hq).choose),
        walkVal (edgeVal d) ((l.map Prod.fst).map Fin.val) =
          c p * T.toFun (η.map continuous_subtype_val) * (c q)⁻¹ := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro p' q hp' hq hchain hp
      obtain rfl : p = p' := by simpa using hp'
      cases l with
      | nil =>
        obtain rfl : p = q := by simpa using hq
        refine ⟨hp, Path.refl _, ?_⟩
        simp [walkVal]
        rw [show (Path.refl (hedge hp).choose).map continuous_subtype_val = Path.refl _ from rfl,
          T.map_refl, mul_one, mul_inv_cancel]
      | cons r l =>
        obtain ⟨hsl, hrest⟩ := List.isChain_cons_cons.1 hchain
        rw [List.getLast?_cons_cons] at hq
        obtain ⟨hq', η, hη⟩ := ih r q rfl hq hrest hsl.2.1
        -- the tetrahedron of the step
        obtain ⟨t, ⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩, ⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ :
            ∃ t, p.1 ∈ range (V' t) ∧ p.2 ∈ range (V' t) ∧ r.1 ∈ range (V' t) ∧
              r.2 ∈ range (V' t) := by
          rcases hsl.2.2 with ⟨e, hF⟩ | ⟨e, hF⟩ <;>
            obtain ⟨t, h₁, h₂, h₃⟩ := (listFace_iff_exists hd hy.label).1 hF
          exacts [⟨t, h₁, h₂, e ▸ h₁, h₃⟩, ⟨t, h₁, h₃, h₂, e ▸ h₃⟩]
        obtain ⟨k, hk, hsep⟩ := hy.isCrossed_iff.1 (hi₁.symm ▸ hi₂.symm ▸ hp)
        have hsep' := (hy.isCrossed_disc_iff hk).1 (hj₁.symm ▸ hj₂.symm ▸ hsl.2.1)
        obtain ⟨w, hw, hwe⟩ := hmid hk hsep
        obtain ⟨w', hw', hwe'⟩ := hmid hk hsep'
        rw [hi₁, hi₂] at hwe
        rw [hj₁, hj₂] at hwe'
        let u : I → stdSimplex ℝ (Fin 4) := fun q =>
          ⟨(1 - (q : ℝ)) • (w : Fin 4 → ℝ) + (q : ℝ) • (w' : Fin 4 → ℝ), convex_stdSimplex ℝ (Fin 4)
            w.2 w'.2 (sub_nonneg.2 q.2.2) q.2.1 (sub_add_cancel _ _)⟩
        have hu : ∀ q, ∑ c ∈ separatedCorners k, (u q : Fin 4 → ℝ) c = 1 / 2 := fun q => by
          show ∑ c ∈ separatedCorners k,
            ((1 - (q : ℝ)) • (w : Fin 4 → ℝ) + (q : ℝ) • (w' : Fin 4 → ℝ)) c = 1 / 2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hw, hw']
          ring
        have hin := fun q => hmemS hk (hu q) rfl
        have hplace : ∀ q : I, placeMap V' t (u q : Fin 4 → ℝ) =
            (1 - (q : ℝ)) • mid (p.1, p.2) + (q : ℝ) • mid (r.1, r.2) := fun q => by
          show placeMap V' t ((1 - (q : ℝ)) • (w : Fin 4 → ℝ) + (q : ℝ) • (w' : Fin 4 → ℝ)) = _
          rw [map_add, map_smul, map_smul, hwe, hwe']
        let δ : Path (hedge hp).choose (hedge hsl.2.1).choose :=
          { toFun := fun q => ⟨⟨placeMap V' t (u q), (hin q).choose⟩, (hin q).choose_spec⟩
            continuous_toFun := by
              refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
              exact (placeMap V' t).continuous_of_finiteDimensional.comp (by fun_prop)
            source' := Subtype.ext (Subtype.ext (by
              simp [u, (hedge hp).choose_spec]; exact hwe))
            target' := Subtype.ext (Subtype.ext (by
              simp [u, (hedge hsl.2.1).choose_spec]; exact hwe')) }
        refine ⟨hq', δ.trans η, ?_⟩
        obtain ⟨m, hm, hm₁, hm₂, hm₃, hm₄⟩ : ∃ m ∈ d.2, (p.1 : ℕ) ∈ m ∧ (p.2 : ℕ) ∈ m ∧
            (r.1 : ℕ) ∈ m ∧ (r.2 : ℕ) ∈ m := by
          rcases hsl.2.2 with ⟨e, m, hm, h₁, h₂, h₃⟩ | ⟨e, m, hm, h₁, h₂, h₃⟩
          exacts [⟨m, hm, h₁, h₂, e ▸ h₁, h₃⟩, ⟨m, hm, h₁, h₃, h₂, e ▸ h₃⟩]
        have hstep : SameMember d p.1 r.1 :=
          ⟨Nat.lt_succ_iff.1 p.1.isLt, Nat.lt_succ_iff.1 r.1.isLt, m, hm, hm₁, hm₃⟩
        have hδ : T.toFun (δ.map continuous_subtype_val) =
            (c p)⁻¹ * stepVal d p.1 r.1 * c r := by
          have hPp := (hα (hedge hp).choose_spec hp).choose_spec.choose_spec
          have hPr := (hα (hedge hsl.2.1).choose_spec hsl.2.1).choose_spec.choose_spec
          simp only [c, dif_pos hp, dif_pos hsl.2.1]
          rw [mul_assoc, eq_inv_mul_iff_mul_eq, ← labelTransport_stepPath hstep, ← T.map_trans,
            ← T.map_trans]
          refine T.map_homotopic (homotopic_of_mem_faceSet hm _ _ (fun q => ?_) fun q => ?_) <;>
            rw [Path.trans_apply] <;> split_ifs
          · rw [hPp]; exact hhalf hm hm₁ hm₂ _
          · show placeMap V' t (u _ : Fin 4 → ℝ) ∈ _
            rw [hplace]
            simp only [mid]
            exact convex_faceSet _ _
              (convex_faceSet _ _ (labelPoint_mem hstep.1 hm₁)
                (labelPoint_mem (Nat.lt_succ_iff.1 p.2.isLt) hm₂) (by norm_num) (by norm_num)
                (by norm_num))
              (convex_faceSet _ _ (labelPoint_mem hstep.2.1 hm₃)
                (labelPoint_mem (Nat.lt_succ_iff.1 r.2.isLt) hm₄) (by norm_num) (by norm_num)
                (by norm_num))
              (sub_nonneg.2 (by linarith [q.2.1, q.2.2])) (by linarith [q.2.1, q.2.2])
              (sub_add_cancel _ _)
          · rw [coe_stepPath]
            exact convex_faceSet _ _ (labelPoint_mem hstep.1 hm₁) (labelPoint_mem hstep.2.1 hm₃)
              (sub_nonneg.2 (le_one _)) (nonneg _) (sub_add_cancel _ _)
          · rw [hPr]; exact hhalf hm hm₃ hm₄ _
        simp only [List.map_cons, walkVal] at hη ⊢
        rw [show edgeVal d p.1 r.1 = stepVal d p.1 r.1 from if_pos hstep, hη, Path.map_trans,
          T.map_trans, hδ]
        group
  -- the component of the first middle
  set m₁ := (hedge hp₀).choose
  set K := connectedComponent m₁
  have hls := hman₂.toOther.locallyPathConnectedSpace
  have hK2 : TopManifold.IsTopologicalManifold 2 K := hman₂.of_isOpen isOpen_connectedComponent
  have hflat : S = Subtype.val ⁻¹' placedBand V' y {0} := by ext u; simp [S, flatSet, placedBand]
  have : CompactSpace S := by
    have := compactSpace_tetrahedraSpace (d := d)
    exact isCompact_iff_compactSpace.1
      (hflat ▸ (isClosed_placedBand_zero y V').preimage continuous_subtype_val).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  -- the surface as placed points
  let ιB : C(placedBand V' y {0}, tetrahedraSpace d) := ⟨fun u => ⟨u, by
    obtain ⟨t, w, -, he⟩ := mem_iUnion.1 u.2
    exact he ▸ hspace ▸ mem_iUnion.2 ⟨t, w, mem_univ _, rfl⟩⟩, by fun_prop⟩
  let toS : C(placedBand V' y {0}, S) := ⟨fun u => ⟨ιB u, hflat ▸ u.2⟩, by fun_prop⟩
  let toB : C(S, placedBand V' y {0}) :=
    ⟨fun u => ⟨(u : tetrahedraSpace d).1, by simpa [hflat] using u.2⟩, by fun_prop⟩
  -- it has edge
  have hbK : (Canon.manifoldBoundary 2 K).Nonempty := by
    obtain ⟨z, hz, hze⟩ := hy.meets_boundary _ (toB m₁).2
    rw [connectedComponentIn_eq_image (toB m₁).2] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have huK : toS u ∈ K :=
      toS.continuous.mapsTo_connectedComponent _ hu
    refine ⟨⟨toS u, huK⟩, ?_⟩
    rw [← hK2.boundary_eq_other, TopManifold.boundary_subtype_of_isOpen isOpen_connectedComponent,
      mem_preimage]
    obtain ⟨z, hz, e⟩ := hze
    obtain rfl : z = ιB u := Subtype.ext e
    exact (hbd (toS u)).2 hz
  have : IsFreeGroup (FundamentalGroup K ⟨m₁, mem_connectedComponent⟩) :=
    hK2.toOther.isFreeGroup_of_manifoldBoundary_nonempty hbK _
  -- its group in that of the space
  let incl : C(K, tetrahedraSpace d) := ⟨fun u => u.1.1, by fun_prop⟩
  obtain ⟨φ, hφ⟩ := T.exists_loopHom incl ⟨m₁, mem_connectedComponent⟩ (c p₀)
  have hinj : Injective φ := by
    refine (injective_iff_map_eq_one φ).2 fun g hg => ?_
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    have h1 := (hφ γ).symm.trans hg
    rw [conj_eq_one_iff, inv_eq_one] at h1
    refine Quotient.sound (homotopic_refl_of_connectedComponent γ ?_)
    obtain ⟨F⟩ := homotopic_refl_of_discsRetreat hy.discsRetreat ιB (fun _ => rfl)
      ((γ.map continuous_subtype_val).map toB.continuous)
      (homotopic_iff_labelTransport.2 (by
        rw [T.map_refl, ← h1]
        exact T.toFun_congr _ _ fun _ => rfl))
    exact ⟨{
      toFun := fun q => toS (F q)
      continuous_toFun := by fun_prop
      map_zero_left := fun q => Subtype.ext (Subtype.ext (by simp [toS, toB, ιB]))
      map_one_left := fun q => Subtype.ext (Subtype.ext (by simp [toS, toB, ιB]))
      prop' := fun u q hq => Subtype.ext (Subtype.ext (by
        simpa [toS, toB, ιB] using congrArg Subtype.val (F.prop' u q hq))) }⟩
  -- the slides lie in it
  have : IsFreeGroup φ.range := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj)
  refine IsFreeGroup.ofMulEquiv (Subgroup.subgroupOfEquivOfLe (K := φ.range) ?_)
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨l, hl₀, hl₁, hl, rfl⟩
  obtain ⟨_, η, hη⟩ := hslide l p₀ p₀ hl₀ hl₁ hl hp₀
  have hηK : ∀ q, η q ∈ K := fun q =>
    (isPreconnected_range η.continuous).subset_connectedComponent ⟨0, η.source⟩ ⟨q, rfl⟩
  let ηK : Path (⟨m₁, mem_connectedComponent⟩ : K) ⟨m₁, mem_connectedComponent⟩ :=
    { toFun := fun q => ⟨η q, hηK q⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext η.source
      target' := Subtype.ext η.target }
  refine ⟨(Path.Homotopic.Quotient.mk ηK)⁻¹, ?_⟩
  rw [map_inv, hφ, hη, T.toFun_congr (ηK.map incl.continuous) (η.map continuous_subtype_val)
    fun _ => rfl]
  group

end LowDimensionalTopology.Tower
