/-
Discs in a ball are moved off another family of discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BandIsotopy
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.NonManifolds

/-!
# Discs in a ball avoid one another

Let two families of disjoint two-sided discs lie in a ball, with rims that do not meet.  The ball
is squeezed onto the two sides of one disc of the second family, fixing the rims of the first and
the discs already avoided; this carries the first family off that disc.  So the rims of the first
family bound disjoint discs missing all of the second, and the two families with these rims are
isotopic.

## Main results

* `SkeinStructure.Guts.exists_isotopy_avoiding`: the isotopy.
-/

open Set Metric Function Topology Canon.DiscInBall BallCut
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The two-sided discs of the first family, squeezed off the members of the second. -/
private theorem exists_discs_avoiding {ι κ : Type} [Finite ι]
    {c : ι → closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : Space) 1}
    {E : κ → Set (closedBall (0 : Space) 1)} (hc : ∀ i, IsOpenEmbedding (c i))
    (hcn : ∀ i p, ‖(c i p : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1)
    (hcd : Pairwise fun i j => Disjoint (range fun z => c i (z, 0)) (range fun z => c j (z, 0)))
    (hE : ∀ j, IsGoodCut Space Plane {x : closedBall (0 : Space) 1 | ‖(x : Space)‖ = 1} (E j))
    (hEd : Pairwise fun j j' => Disjoint (E j) (E j'))
    (hrim : ∀ i j (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → c i (z, 0) ∉ E j) (s : Finset κ) :
    ∃ c' : ι → closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : Space) 1,
      (∀ i, IsOpenEmbedding (c' i)) ∧
      (∀ i p, ‖(c' i p : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) ∧
      Pairwise (fun i j => Disjoint (range fun z => c' i (z, 0)) (range fun z => c' j (z, 0))) ∧
      (∀ i (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → c' i (z, 0) = c i (z, 0)) ∧
      ∀ i z, ∀ j ∈ s, c' i (z, 0) ∉ E j := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨c, hc, hcn, hcd, fun _ _ _ => rfl, by simp⟩
  | insert j s hjs ih =>
    obtain ⟨c₁, h₁, hn₁, hd₁, hr₁, ha₁⟩ := ih
    obtain ⟨A, A', hcut, hsA, hsA'⟩ := hE j
    let S : Set (closedBall (0 : Space) 1) := {x | ‖(x : Space)‖ = 1}
    let R : ι → Circle → closedBall (0 : Space) 1 := fun i u =>
      c₁ i (⟨u, mem_closedBall_zero_iff.2 u.norm_coe.le⟩, 0)
    have hRc : ∀ i, Continuous (R i) := fun i => (h₁ i).continuous.comp (by fun_prop)
    have hRE : ∀ i u l, R i u ∉ E l := fun i u l => by
      show c₁ i (_, 0) ∉ E l
      rw [hr₁ i _ u.norm_coe]
      exact hrim i l _ u.norm_coe
    -- what is to stay fixed
    let M : Set (closedBall (0 : Space) 1) := (⋃ i, range (R i)) ∪ ⋃ l ∈ s, E l
    have hM : IsCompact M := (isCompact_iUnion fun i => isCompact_range (hRc i)).union
      (s.isCompact_biUnion fun l _ => by
        obtain ⟨_, _, h, -⟩ := hE l
        exact h.disc.isCompact)
    have hMD : Disjoint M (E j) := by
      refine disjoint_union_left.2 ⟨disjoint_iUnion_left.2 fun i => disjoint_left.2 ?_,
        disjoint_iUnion₂_left.2 fun l hl => hEd (ne_of_mem_of_not_mem hl hjs)⟩
      rintro _ ⟨u, rfl⟩
      exact hRE i u j
    have side : ∀ {P Q : Set (closedBall (0 : Space) 1)}, IsCut Space Plane S (E j) P Q →
        IsSqueezable S (E j) P →
        ∃ sq : closedBall (0 : Space) 1 ≃ₜ P, ∀ i, range (R i) ⊆ P \ E j →
          ∃ d : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : Space) 1, IsOpenEmbedding d ∧
            (∀ p, ‖(d p : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) ∧
            (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d (z, 0) = c₁ i (z, 0)) ∧
            (∀ z, d (z, 0) = sq (c₁ i (z, 0)) ∧ d (z, 0) ∈ P \ E j) ∧
            ∀ z, ∀ l ∈ s, d (z, 0) ∉ E l := by
      intro P Q hPQ hsq
      obtain ⟨sq, hsq, hsqS⟩ := hsq (P ∩ M) (hM.inter_left hPQ.left.isClosed) fun x hx =>
        ⟨hx.1, disjoint_left.1 hMD hx.2⟩
      refine ⟨sq, fun i hi => ?_⟩
      have hfixR : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
          (sq (c₁ i (z, 0)) : closedBall (0 : Space) 1) =
          c₁ i (z, 0) ∧ c₁ i (z, 0) ∈ P \ E j := fun z hz => by
        have hmem : c₁ i (z, 0) ∈ range (R i) := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
        exact ⟨hsq _ ⟨(hi hmem).1, Or.inl (mem_iUnion.2 ⟨i, hmem⟩)⟩, hi hmem⟩
      have hoff : ∀ z, (sq (c₁ i (z, 0)) : closedBall (0 : Space) 1) ∉ E j := fun z h => by
        have hz : c₁ i (z, 0) ∈ S := (hsqS _).1 (Or.inr h)
        obtain ⟨he, hm⟩ := hfixR z ((hn₁ i _).1 hz)
        exact hm.2 (he ▸ h)
      have hQ : ∀ x ∈ P, x ∉ E j → x ∉ Q := fun x hP hD hQ => hD (hPQ.inter ▸ ⟨hP, hQ⟩)
      obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
        (isCompact_univ (X := closedBall (0 : ℂ) 1)) (isCompact_singleton (x := (0 : ℝ)))
        (hPQ.right.isClosed.isOpen_compl.preimage
          (continuous_subtype_val.comp (sq.continuous.comp (h₁ i).continuous)))
        (by rintro ⟨z, t⟩ ⟨-, rfl : t = 0⟩; exact hQ _ (sq _).2 (hoff z))
      obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
      let g : ℝ → ℝ := fun t => ε * (orderIsoIooNegOneOne ℝ t : ℝ)
      have hg : IsOpenEmbedding g := (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
      have hgv : ∀ t, g t ∈ v := fun t => hεv <| by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε]
        exact mul_lt_of_lt_one_right hε (abs_lt.2 (orderIsoIooNegOneOne ℝ t).2)
      have hg0 : g 0 = 0 := by
        simp [g, orderIsoIooNegOneOne]
        exact Or.inr (zero_div _)
      let d₀ : closedBall (0 : ℂ) 1 × ℝ → P := fun p => sq (c₁ i (p.1, g p.2))
      have hd₀ : IsOpenEmbedding d₀ := sq.isOpenEmbedding.comp
        ((h₁ i).comp (IsOpenEmbedding.id.prodMap hg))
      have hdQ : ∀ p, (d₀ p : closedBall (0 : Space) 1) ∉ Q := fun p =>
        huv (show (p.1, g p.2) ∈ u ×ˢ v from ⟨hu (mem_univ _), hgv p.2⟩)
      refine ⟨fun p => d₀ p, ⟨IsEmbedding.subtypeVal.comp hd₀.isEmbedding, ?_⟩, fun p => ?_,
        fun z hz => ?_, fun z => ?_, fun z l hl h => ?_⟩
      · obtain ⟨O, hO, hOd⟩ := isOpen_induced_iff.1 hd₀.isOpen_range
        convert hO.inter hPQ.right.isClosed.isOpen_compl using 1
        ext x
        refine ⟨?_, fun hx => ?_⟩
        · rintro ⟨p, rfl⟩
          exact ⟨(Set.ext_iff.1 hOd (d₀ p)).2 (mem_range_self p), hdQ p⟩
        · have hxP : x ∈ P := (hPQ.cover.symm.subset (mem_univ x)).resolve_right hx.2
          obtain ⟨p, hp⟩ := (Set.ext_iff.1 hOd ⟨x, hxP⟩).1 hx.1
          exact ⟨p, congrArg Subtype.val hp⟩
      · refine ⟨fun h => ?_, fun h => ?_⟩
        · exact (hn₁ i (p.1, g p.2)).1 ((hsqS _).1 (Or.inl h))
        · rcases (hsqS (c₁ i (p.1, g p.2))).2 ((hn₁ i (p.1, g p.2)).2 h) with h' | h'
          · exact h'
          · exact absurd (hPQ.inter.symm.subset h').2 (hdQ p)
      · show (sq (c₁ i (z, g 0)) : closedBall (0 : Space) 1) = _
        rw [hg0]
        exact (hfixR z hz).1
      · show ((sq (c₁ i (z, g 0)) : closedBall (0 : Space) 1) = _) ∧ _
        rw [hg0]
        refine ⟨rfl, ?_⟩
        show (sq (c₁ i (z, g 0)) : closedBall (0 : Space) 1) ∈ _
        rw [hg0]
        exact ⟨(sq _).2, hoff z⟩
      · replace h : (sq (c₁ i (z, 0)) : closedBall (0 : Space) 1) ∈ E l := by
          rw [← hg0]; exact h
        have he := sq.injective (Subtype.ext
          (hsq _ ⟨(sq (c₁ i (z, 0))).2, Or.inr (mem_iUnion₂.2 ⟨l, hl, h⟩)⟩))
        exact ha₁ i z l hl (he ▸ h)
    obtain ⟨sq, hsq⟩ := side hcut hsA
    obtain ⟨sq', hsq'⟩ := side hcut.symm hsA'
    have hside : ∀ i, range (R i) ⊆ A \ E j ∨ range (R i) ⊆ A' \ E j := fun i =>
      hcut.subset_or (isPreconnected_range (hRc i)) (disjoint_left.2 fun x hx => by
        obtain ⟨u, rfl⟩ := hx
        exact hRE i u j)
    have hall : ∀ i, ∃ d : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : Space) 1,
        IsOpenEmbedding d ∧ (∀ p, ‖(d p : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1) ∧
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d (z, 0) = c₁ i (z, 0)) ∧
        ((∀ z, d (z, 0) = sq (c₁ i (z, 0)) ∧ d (z, 0) ∈ A \ E j) ∨
          ∀ z, d (z, 0) = sq' (c₁ i (z, 0)) ∧ d (z, 0) ∈ A' \ E j) ∧
        ∀ z, ∀ l ∈ s, d (z, 0) ∉ E l := fun i => by
      rcases hside i with h | h
      · obtain ⟨d, h1, h2, h3, h4, h5⟩ := hsq i h
        exact ⟨d, h1, h2, h3, Or.inl h4, h5⟩
      · obtain ⟨d, h1, h2, h3, h4, h5⟩ := hsq' i h
        exact ⟨d, h1, h2, h3, Or.inr h4, h5⟩
    choose d hd hdn hdr hdside hda using hall
    refine ⟨d, hd, hdn, fun i i' hii => disjoint_left.2 ?_,
      fun i z hz => (hdr i z hz).trans (hr₁ i z hz), fun i z l hl => ?_⟩
    · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
      replace hz' : d i' (z', 0) = d i (z, 0) := hz'
      have hne : c₁ i' (z', 0) ≠ c₁ i (z, 0) := fun h =>
        disjoint_left.1 (hd₁ hii) ⟨z, rfl⟩ ⟨z', h⟩
      have hsep : ∀ {x : closedBall (0 : Space) 1}, x ∈ A \ E j → x ∉ A' \ E j :=
        fun h h' => h.2 (hcut.inter ▸ ⟨h.1, h'.1⟩)
      rcases hdside i with h | h <;> rcases hdside i' with h' | h'
      · rw [(h z).1, (h' z').1] at hz'
        exact hne (sq.injective (Subtype.ext hz'))
      · exact hsep (hz' ▸ (h z).2) (h' z').2
      · exact hsep (h' z').2 (hz' ▸ (h z).2)
      · rw [(h z).1, (h' z').1] at hz'
        exact hne (sq'.injective (Subtype.ext hz'))
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · rcases hdside i with h | h <;> exact (h z).2.2
      · exact hda i z l hl

variable {X : Type*} [TopologicalSpace X]

/-- **Discs of a ball are moved off another family.**  Two families of disjoint two-sided discs of
a ball with disjoint rims: an isotopy fixed off the open ball makes the middles disjoint. -/
theorem exists_isotopy_avoiding [T2Space X] {ι κ : Type} [Finite ι] [Finite κ] {B T : Set X}
    (hB : IsBallPair (ℂ × ℝ) B T) (hfr : ∀ y ∈ B, y ∈ frontier B → y ∈ T)
    (c : ι → closedBall (0 : ℂ) 1 × ℝ → X) (e : κ → closedBall (0 : ℂ) 1 × ℝ → X)
    (hc : ∀ i, IsEmbedding (c i) ∧ range (c i) ⊆ B ∧
      IsOpen (Subtype.val ⁻¹' range (c i) : Set B))
    (he : ∀ j, IsEmbedding (e j) ∧ range (e j) ⊆ B ∧
      IsOpen (Subtype.val ⁻¹' range (e j) : Set B))
    (hcd : Pairwise fun i i' =>
      Disjoint (range fun z => c i (z, 0)) (range fun z => c i' (z, 0)))
    (hed : Pairwise fun j j' =>
      Disjoint (range fun z => e j (z, 0)) (range fun z => e j' (z, 0)))
    (hrim : ∀ i j (z z' : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ = 1 → ‖(z' : ℂ)‖ = 1 →
      c i (z, 0) ≠ e j (z', 0)) :
    ∃ h : I → X ≃ₜ X, Continuous (fun p : I × X => h p.1 p.2) ∧ h 0 = Homeomorph.refl X ∧
      (∀ t y, (y ∈ B → y ∈ T) → h t y = y) ∧
      ∀ i j, Disjoint (h 1 '' range fun z => c i (z, 0)) (range fun z => e j (z, 0)) := by
  classical
  obtain ⟨a, ha⟩ := hB
  obtain ⟨q, hq⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ × ℝ) (F := Space)
    (by simp [Complex.finrank_real_complex]) (convex_closedBall (0 : ℂ × ℝ) 1)
    (isCompact_closedBall 0 1) (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
    (convex_closedBall (0 : Space) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : Space) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hq
  let φ : B ≃ₜ closedBall (0 : Space) 1 := a.trans q
  have hφ : ∀ x : B, ‖(φ x : Space)‖ = 1 ↔ (x : X) ∈ T := fun x => by
    rw [ha x]
    exact (hq (a x)).symm
  have lift : ∀ {f : closedBall (0 : ℂ) 1 × ℝ → X}, IsEmbedding f ∧ range f ⊆ B ∧
      IsOpen (Subtype.val ⁻¹' range f : Set B) →
      ∃ g : closedBall (0 : ℂ) 1 × ℝ → closedBall (0 : Space) 1, IsOpenEmbedding g ∧
        (∀ p, (φ.symm (g p) : X) = f p) ∧ ∀ p, ‖(g p : Space)‖ = 1 ↔ ‖(p.1 : ℂ)‖ = 1 := by
    intro f hf
    let f' : closedBall (0 : ℂ) 1 × ℝ → B := fun p => ⟨f p, hf.2.1 (mem_range_self p)⟩
    have hf' : IsOpenEmbedding f' := by
      refine ⟨IsEmbedding.codRestrict hf.1 B _, ?_⟩
      convert hf.2.2 using 1
      ext x
      exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    have hg : IsOpenEmbedding (φ ∘ f') := φ.isOpenEmbedding.comp hf'
    refine ⟨φ ∘ f', hg, fun p => congrArg Subtype.val (φ.symm_apply_apply (f' p)), fun p => ?_⟩
    have h := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 3) hg p
    rw [TopManifold.boundary_closedBall] at h
    refine h.trans ?_
    have h' := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := p.1) (x := p.2)
      (Manifold3.exists_complexClosedBall_chart p.1) (Real.exists_chart_euclideanSpace p.2)
    rw [TopManifold.boundary_complexClosedBall] at h'
    exact h'
  choose c₀ hc₀ hcv hcn using fun i => lift (hc i)
  choose e₀ he₀ hev hen using fun j => lift (he j)
  obtain ⟨eP, heP⟩ := exists_homeomorph_complexDisc
  have hD : ∀ j, (range fun z => e₀ j (z, 0)) = range fun z => e₀ j (eP z, 0) := fun j =>
    (eP.surjective.range_comp fun z => e₀ j (z, 0)).symm
  have hcd₀ : Pairwise fun i i' =>
      Disjoint (range fun z => c₀ i (z, 0)) (range fun z => c₀ i' (z, 0)) := fun i i' hii =>
    disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1 (hcd hii) ⟨z, (hcv i _).symm⟩
      ⟨z', by dsimp at hz hz' ⊢; rw [← hcv i', hz', ← hz]⟩
  obtain ⟨c₁, h₁, hn₁, hd₁, hr₁, ha₁⟩ := exists_discs_avoiding
    (E := fun j => range fun z => e₀ j (z, 0)) hc₀ hcn hcd₀
    (fun j => by
      rw [hD]
      exact isGoodCut_of_disc (c := fun p => e₀ j (eP p.1, p.2))
        ((he₀ j).comp (eP.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
        fun p => by rw [hen, heP])
    (fun j j' hjj => disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
      disjoint_left.1 (hed hjj) ⟨z, (hev j _).symm⟩
        ⟨z', by dsimp at hz hz' ⊢; rw [← hev j', hz', ← hz]⟩)
    (fun i j z hz ⟨z', hz'⟩ => by
      dsimp at hz'
      exact hrim i j z z' hz ((hen j (z', 0)).1 (hz' ▸ (hcn i (z, 0)).2 hz))
        (by rw [← hcv, ← hz', hev]))
    (@Finset.univ κ (Fintype.ofFinite κ))
  have := Fintype.ofFinite ι
  let k := (Fintype.equivFin ι).symm
  obtain ⟨h, hh, hh0, hfix, himg⟩ := exists_isotopy_discs φ
    (fun x hx => (hφ x).2 (hfr _ x.2 hx))
    (c := fun n p => φ.symm (c₀ (k n) p)) (c' := fun n p => φ.symm (c₁ (k n) p))
    (fun n => φ.symm.isOpenEmbedding.comp (hc₀ _)) (fun n => φ.symm.isOpenEmbedding.comp (h₁ _))
    (fun n p => by rw [φ.apply_symm_apply]; exact hcn _ p)
    (fun n p => by rw [φ.apply_symm_apply]; exact hn₁ _ p)
    (fun n n' hnn => disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1
      (hcd₀ (k.injective.ne hnn)) ⟨z, rfl⟩ ⟨z', φ.symm.injective (hz'.trans hz.symm)⟩)
    (fun n n' hnn => disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ => disjoint_left.1
      (hd₁ (k.injective.ne hnn)) ⟨z, rfl⟩ ⟨z', φ.symm.injective (hz'.trans hz.symm)⟩)
    (fun n => image_congr fun z hz => congrArg φ.symm (hr₁ _ z hz).symm)
  refine ⟨h, hh, hh0, fun t y hy => hfix t y fun hyB => (hφ _).2 (hy hyB), fun i j => ?_⟩
  obtain ⟨n, rfl⟩ := k.surjective i
  have hn := himg n
  simp only [hcv] at hn
  rw [hn]
  refine disjoint_left.2 fun x ⟨z, hz⟩ ⟨z', hz'⟩ =>
    ha₁ (k n) z j (@Finset.mem_univ κ (Fintype.ofFinite κ) j) ⟨z', ?_⟩
  refine φ.symm.injective (Subtype.ext ?_)
  rw [hev]
  exact hz'.trans hz.symm

end SkeinStructure.Guts

end
