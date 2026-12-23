import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Manifold

/-!
# Pushing the closed side of a splitting into its interior

The closed first handlebody of a splitting, read in the open standard handlebody through a
diffeomorphism of the interior, is the part below a level of the collar.

## Main results

* `WRT.HeegaardSplitting.boundary_closedLower`
* `WRT.HeegaardSplitting.exists_push`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace WRT.HeegaardSplitting

open Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- The boundary of the closed first handlebody is the Heegaard surface. -/
theorem boundary_closedLower :
    TopManifold.boundary 3 ((s.upper : Set SphereThree)ᶜ : Set SphereThree) =
      Subtype.val ⁻¹' (((s.lower : Set SphereThree) ∪ s.upper)ᶜ) := by
  have hS := Bridge.isHeegaardSplitting_toOther s.isHeegaardSplitting
  rw [TopManifold.boundary_eq_other_of_other hS.isHandlebody_left.isTopologicalManifoldWithBoundary]
  ext x
  rw [← Subtype.val_injective.mem_set_image (s := Canon.manifoldBoundary 3 _),
    hS.inter_eq_boundary_left]
  simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_union, not_or]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- The closed first handlebody embedded in the open standard one as the part below the level
`7 / 8` of the collar: the band of heights `[-1 / 2, 0]` is squeezed to `[-1 / 2, -1 / 4]`. -/
theorem exists_push (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    (a : openUnitInterval) (ha : (a : ℝ) = 7 / 8) :
    ∃ j : C(((s.upper : Set SphereThree)ᶜ : Set SphereThree), standardHandlebodyUnion [g]),
      Injective j ∧ range j = (c '' (univ ×ˢ Ioi a))ᶜ ∧
      ∀ (p : F) (u : ℝ) (hu : s.bicollar (p, u) ∈ (s.upper : Set SphereThree)ᶜ)
          (t : openUnitInterval),
        -1 / 2 ≤ u → u ≤ 0 → (t : ℝ) = (7 + 2 * u) / 8 →
          j ⟨s.bicollar (p, u), hu⟩ = c (p, t) := by
  have := s.compactSpace
  have := (compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph s.injective
    s.image_zero).2.1
  have hcol := s.isSplittingCollar
  have hB : Continuous s.bicollar := s.isLocalDiffeomorph.contMDiff.continuous
  have hBo : IsOpenEmbedding s.bicollar :=
    .of_continuous_injective_isOpenMap hB s.injective s.isLocalDiffeomorph.isOpenMap
  set H := (s.upper : Set SphereThree)ᶜ
  let ρ : ℝ → ℝ := fun u => min u (u / 2 - 1 / 4)
  have hρi : Injective ρ := StrictMono.injective fun u v h =>
    lt_min ((min_le_left _ _).trans_lt h)
      ((min_le_right _ _).trans_lt (by linarith : u / 2 - 1 / 4 < v / 2 - 1 / 4))
  have hρlow : ∀ u ≤ -1 / 2, ρ u = u := fun u hu => min_eq_left (by linarith)
  let G : H → SphereThree := fun x => _root_.Manifold.bicollarMap s.bicollar ρ x
  have hle : ∀ {p : F} {u : ℝ}, s.bicollar (p, u) ∈ H → u ≤ 0 := fun h =>
    not_lt.1 fun hu => h (s.mem_upper _ _ hu)
  -- the pushed points lie in the interior
  have hGl : ∀ x, G x ∈ s.lower := fun x => by
    by_cases hr : (x : SphereThree) ∈ range s.bicollar
    · obtain ⟨⟨p, u⟩, hx⟩ := hr
      simp only [G, ← hx, _root_.Manifold.bicollarMap_apply s.injective]
      exact s.mem_lower _ _
        ((min_le_right _ _).trans_lt (by linarith [hle (hx ▸ x.2 : s.bicollar (p, u) ∈ H)]))
    · simp only [G, _root_.Manifold.bicollarMap_of_notMem_range hr]
      by_contra hl
      obtain ⟨⟨p, u⟩, -, hpu⟩ : (x : SphereThree) ∈ s.bicollar '' (univ ×ˢ {0}) :=
        s.image_zero ▸ fun h => h.elim hl x.2
      exact hr ⟨(p, u), hpu⟩
  have hGc : Continuous G := by
    let P : Set SphereThree := s.bicollar '' (univ ×ˢ Icc (-1 / 2 : ℝ) 0)
    let R : Set SphereThree := H \ s.bicollar '' (univ ×ˢ Ioo (-1 / 2 : ℝ) 1)
    have hP : IsClosed P := ((isCompact_univ.prod isCompact_Icc).image hB).isClosed
    have hR : IsClosed R :=
      s.upper.isOpen.isClosed_compl.sdiff (hBo.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
    have hcP : ContinuousOn (_root_.Manifold.bicollarMap s.bicollar ρ) P := by
      have : Nonempty (F × ℝ) := ⟨(Classical.arbitrary F, 0)⟩
      have hinv : ContinuousOn (invFun s.bicollar) P :=
        (hBo.isInducing.continuousOn_iff.2
          (continuousOn_id.congr fun y hy => invFun_eq hy)).mono (image_subset_range _ _)
      refine (hB.comp_continuousOn (hinv.fst.prodMk
        ((by fun_prop : Continuous ρ).comp_continuousOn hinv.snd))).congr ?_
      rintro _ ⟨q, -, rfl⟩
      simp [_root_.Manifold.bicollarMap_apply s.injective, leftInverse_invFun s.injective q]
    have hcR : ContinuousOn (_root_.Manifold.bicollarMap s.bicollar ρ) R :=
      continuousOn_id.congr fun x hx => by
        by_cases hr : x ∈ range s.bicollar
        · obtain ⟨⟨p, u⟩, rfl⟩ := hr
          refine _root_.Manifold.bicollarMap_apply_of_eq s.injective (hρlow u (not_lt.1 fun h =>
            hx.2 ⟨(p, u), ⟨trivial, h, (hle hx.1).trans_lt one_pos⟩, rfl⟩))
        · exact _root_.Manifold.bicollarMap_of_notMem_range hr _
    refine ((hcP.union_of_isClosed hcR hP hR).comp_continuous continuous_subtype_val fun x => ?_)
    by_cases hx : (x : SphereThree) ∈ s.bicollar '' (univ ×ˢ Ioo (-1 / 2 : ℝ) 1)
    · obtain ⟨⟨p, u⟩, ⟨-, hu⟩, hpu⟩ := hx
      exact .inl ⟨(p, u), ⟨trivial, hu.1.le, hle (hpu ▸ x.2 : s.bicollar (p, u) ∈ H)⟩, hpu⟩
    · exact .inr ⟨x.2, hx⟩
  let j : C(H, standardHandlebodyUnion [g]) :=
    ⟨fun x => e.symm ⟨G x, hGl x⟩, e.symm.continuous.comp (hGc.subtype_mk hGl)⟩
  have hej : ∀ x, (e (j x) : SphereThree) = G x := fun x => by
    simp [j]
  have hval : ∀ y, (∃ q, q ∈ univ ×ˢ Ioi a ∧ c q = y) ↔
      ∃ p v, -1 / 4 < v ∧ v < 0 ∧ s.bicollar (p, v) = (e y : SphereThree) := fun y => by
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      have ht' : (7 / 8 : ℝ) < t := ha ▸ ht
      exact ⟨p, -2 * (1 - (t : ℝ)), by linarith, by linarith [t.2.2],
        (hec p t (by linarith)).symm⟩
    · rintro ⟨p, v, h1, h2, hv⟩
      let t : openUnitInterval := ⟨1 + v / 2, by show (0 : ℝ) < _; linarith,
        by show _ < (1 : ℝ); linarith⟩
      refine ⟨(p, t), ⟨trivial, show (a : ℝ) < 1 + v / 2 by linarith⟩,
        e.injective (Subtype.ext ?_)⟩
      show (e (c (p, t)) : SphereThree) = e y
      rw [hec p t (show (1 / 2 : ℝ) < 1 + v / 2 by linarith), ← hv]
      exact congrArg (fun r => s.bicollar (p, r)) (by simp only [t]; ring)
  refine ⟨j, fun x y h => Subtype.ext (_root_.Manifold.injective_bicollarMap s.injective hρi
    (by rw [← hej, ← hej, h] : G x = G y)), ?_, fun p u hu t h1 h2 ht => ?_⟩
  · ext y
    rw [mem_compl_iff, mem_image, hval]
    constructor
    · rintro ⟨x, rfl⟩ ⟨p, v, h1, h2, hv⟩
      rw [hej] at hv
      by_cases hr : (x : SphereThree) ∈ range s.bicollar
      · obtain ⟨⟨p', u⟩, hx⟩ := hr
        simp only [G, ← hx, _root_.Manifold.bicollarMap_apply s.injective] at hv
        have hv' : v = ρ u := congrArg Prod.snd (s.injective hv)
        have hu : u ≤ 0 := hle (hx ▸ x.2 : s.bicollar (p', u) ∈ H)
        linarith [(min_le_right u (u / 2 - 1 / 4) : ρ u ≤ _)]
      · simp only [G, _root_.Manifold.bicollarMap_of_notMem_range hr] at hv
        exact hr ⟨(p, v), hv⟩
    · intro hy
      have hyH : (e y : SphereThree) ∈ H := fun h => Set.disjoint_left.1 hcol.disjoint (e y).2 h
      suffices h : ∃ x : H, G x = (e y : SphereThree) by
        obtain ⟨x, hx⟩ := h
        exact ⟨x, e.injective (Subtype.ext ((hej x).trans hx))⟩
      by_cases hr : (e y : SphereThree) ∈ range s.bicollar
      · obtain ⟨⟨p, v⟩, hv⟩ := hr
        have hv0 : v < 0 := (hcol.mem_left_iff p v).1 (hv ▸ (e y).2)
        have hv1 : v ≤ -1 / 4 := not_lt.1 fun h => hy ⟨p, v, h, hv0, hv⟩
        obtain ⟨u, hu0, hu⟩ : ∃ u ≤ (0 : ℝ), ρ u = v := by
          rcases le_or_gt v (-1 / 2) with h | h
          · exact ⟨v, hv0.le, hρlow v h⟩
          · exact ⟨2 * v + 1 / 2, by linarith, by
              simp only [ρ]; rw [min_eq_right (by linarith)]; ring⟩
        exact ⟨⟨s.bicollar (p, u), fun h => (not_lt.2 hu0) ((hcol.mem_right_iff p u).1 h)⟩, by
          simp only [G, _root_.Manifold.bicollarMap_apply s.injective, hu, hv]⟩
      · exact ⟨⟨_, hyH⟩, _root_.Manifold.bicollarMap_of_notMem_range hr _⟩
  · refine e.injective (Subtype.ext ?_)
    show (e (j _) : SphereThree) = e (c (p, t))
    rw [hej, hec p t (by linarith)]
    simp only [G, _root_.Manifold.bicollarMap_apply s.injective, ρ]
    refine congrArg (fun r => s.bicollar (p, r)) ?_
    rw [min_eq_right (by linarith), ht]
    ring

end WRT.HeegaardSplitting

end
