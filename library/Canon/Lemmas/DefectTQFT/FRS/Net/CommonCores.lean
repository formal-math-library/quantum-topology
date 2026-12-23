/-
Two nets with common cores at the interior marks.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Boundary
import Canon.Lemmas.DefectTQFT.FRS.Net.CoreFaces

/-!
# Common cores

Two nets through finitely many marks, with plane faces, become by moves at the marks two nets
which agree in small discs around the interior marks
(`DefectTQFT.Net.exists_commonCores`).
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff Real

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Being a star depends on the part in the disc only. -/
theorem IsStar.congr_inter {n : ℕ} {G G' : Set X} {D : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G D θ) (he : G ∩ D.carrier = G' ∩ D.carrier) : IsStar G' D θ :=
  ⟨h.pos, h.continuous, h.smooth, h.separated, by rw [← he]; exact h.image_eq⟩

/-- Finitely many directions leave two others free, with their opposites. -/
theorem exists_free_angles {F : Set Plane} (hF : F.Finite) :
    ∃ u t : ℝ, dir u ∉ F ∧ dir (u + π) ∉ F ∧ dir t ∉ F ∧
      dir t ≠ dir u ∧ dir t ≠ dir (u + π) := by
  have hpre : ∀ F' : Set Plane, F'.Finite → (Ico 0 π ∩ dir ⁻¹' F').Finite := fun F' h =>
    Set.Finite.of_finite_image (h.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      fun x hx y hy he => by
        obtain ⟨k, hk⟩ := dir_eq_dir_iff.1 he
        have hπ := Real.pi_pos
        have hlt : |(k : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> nlinarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
        have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        simp [hk0] at hk
        exact hk.symm
  obtain ⟨u, hu, hu'⟩ := ((Ico_infinite Real.pi_pos).sdiff (hpre (F ∪ (fun v => -v) '' F)
    (hF.union (hF.image _)))).nonempty
  obtain ⟨t, ht, ht'⟩ := ((Ico_infinite Real.pi_pos).sdiff
    (hpre (F ∪ {dir u, dir (u + π)}) (hF.union (toFinite _)))).nonempty
  simp only [mem_inter_iff, mem_preimage, mem_union, mem_image, mem_insert_iff,
    mem_singleton_iff, not_and, not_or, not_exists] at hu' ht'
  have hneg : dir (u + π) = -dir u := by
    ext i
    fin_cases i <;> simp [dir]
  refine ⟨u, t, (hu' hu).1, fun h => ?_, (ht' ht).1, (ht' ht).2.1, (ht' ht).2.2⟩
  exact (hu' hu).2 _ h (by rw [hneg, neg_neg])

/-- The graft of several cores. -/
def graftAll {ι : Type*} (D : ι → Disc X) (u : ι → ℝ) (S : Finset ι) (G : Set X) : Set X :=
  G \ (⋃ i ∈ S, (D i).half.openPart) ∪ ⋃ i ∈ S, (D i).core (u i)

variable [T2Space X]

/-- **Grafts of several cores.** -/
theorem graftAll_spec {ι : Type*} [DecidableEq ι] {D : ι → Disc X} {u : ι → ℝ} {S : Finset ι} {M G : Set X}
    (hoff : ∀ i, (D i).radius < (D i).centre 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (D i).carrier (D j).carrier) (hG : IsNet G)
    (hM : ∀ i, M ∩ (D i).carrier ⊆ {(D i).centrePt})
    (hstar : ∀ i ∈ S, (∃ (n : ℕ) (θ : Fin n → ℝ → ℝ),
      IsStar (G ∪ (D i).chord (u i) (D i).radius) (D i) θ) ∧
      G ∩ (D i).chord (u i) (D i).radius ⊆ {(D i).centrePt}) :
    IsNet (graftAll D u S G) ∧ (M ⊆ G → M ⊆ graftAll D u S G) ∧
      (∀ i ∉ S, graftAll D u S G ∩ (D i).carrier = G ∩ (D i).carrier) ∧
      ∀ j ∈ S, ∀ T ⊆ S.erase j, graftAll D u (insert j T) G =
        (D j).graft (u j) (graftAll D u T G) := by
  have hcore : ∀ i, (D i).core (u i) ⊆ (D i).carrier := fun i x hx => by
    rcases hx with (h | h) | h
    · exact (D i).openPart_subset_carrier ((D i).half_subset_openPart
        ((D i).half.rim_subset_carrier h))
    · exact (((D i).mem_chord_iff (hoff i) (half_le_self (D i).radius_pos.le)).1 h).1
    · exact ⟨h.1, (mem_sphere.1 h.2).le.trans (show (D i).radius / 4 ≤ (D i).radius by
        linarith [(D i).radius_pos])⟩
  have hhalf : ∀ i, (D i).half.openPart ⊆ (D i).carrier := fun i x hx =>
    (D i).openPart_subset_carrier ((D i).half_subset_openPart
      ((D i).half.openPart_subset_carrier hx))
  have hout : ∀ T : Finset ι, ∀ i ∉ T, graftAll D u T G ∩ (D i).carrier = G ∩ (D i).carrier := by
    intro T i hi
    have hne : ∀ j ∈ T, j ≠ i := fun j hj h => hi (h ▸ hj)
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inl ⟨hx.1, fun h => ?_⟩, hx.2⟩
    · rintro x ⟨h | h, hx⟩
      · exact ⟨h.1, hx⟩
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
        exact absurd hx ((hdisj j i (hne j hj)).notMem_of_mem_left (hcore j hxj))
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact (hdisj j i (hne j hj)).notMem_of_mem_left (hhalf j hxj) hx.2
  have hins : ∀ j ∈ S, ∀ T ⊆ S.erase j, graftAll D u (insert j T) G =
      (D j).graft (u j) (graftAll D u T G) := by
    intro j _ T hT
    have hjT : j ∉ T := fun h => (Finset.mem_erase.1 (hT h)).1 rfl
    simp only [graftAll, Disc.graft, Finset.set_biUnion_insert]
    ext x
    simp only [mem_union, Set.mem_sdiff]
    constructor
    · rintro (⟨hx, hno⟩ | h | h)
      · exact Or.inl ⟨Or.inl ⟨hx, fun h => hno (Or.inr h)⟩, fun h => hno (Or.inl h)⟩
      · exact Or.inr h
      · refine Or.inl ⟨Or.inr h, fun hj' => ?_⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        exact (hdisj i j fun e => hjT (e ▸ hi)).notMem_of_mem_left (hcore i hxi) (hhalf j hj')
    · rintro (⟨⟨hx, hno⟩ | h, hj'⟩ | h)
      · exact Or.inl ⟨hx, fun h => h.elim hj' hno⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  refine ⟨?_, ?_, fun i hi => hout S i hi, hins⟩
  all_goals
    suffices h : ∀ T ⊆ S, IsNet (graftAll D u T G) ∧ (M ⊆ G → M ⊆ graftAll D u T G) by
      first | exact (h S subset_rfl).1 | exact (h S subset_rfl).2
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      simp only [graftAll, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty,
        union_empty]
      exact ⟨hG, id⟩
    | insert j T hjT ih =>
      obtain ⟨hn, hMT⟩ := ih fun i hi => hT (Finset.mem_insert_of_mem hi)
      have hj := hT (Finset.mem_insert_self j T)
      rw [hins j hj T fun i hi => Finset.mem_erase.2
        ⟨fun e => hjT (e ▸ hi), hT (Finset.mem_insert_of_mem hi)⟩]
      obtain ⟨⟨n, θ, hs⟩, hmeet⟩ := hstar j hj
      have he := hout T j hjT
      refine ⟨isNet_graft hn (hs.congr_inter ?_) (hoff j) (fun x hx => hmeet ⟨?_, hx.2⟩),
        fun h => Disc.subset_graft (hoff j) (hMT h) (hM j)⟩
      · rw [union_inter_distrib_right, union_inter_distrib_right, he]
      · exact (he ▸ ⟨hx.1, (((D j).mem_chord_iff (hoff j) le_rfl).1 hx.2).1⟩ :
          x ∈ G ∩ (D j).carrier).1

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- **Common cores.** Two nets through the marks with plane faces become, by moves at the interior
marks in discs concentric with given ones, nets with plane faces that agree with a third one near these marks:
on an open set `O₀` around the closure of an open set `O` around them.  The nets hold the frontiers
of both, and near each point outside `O₀` what lies outside is connected and leaves a
neighbourhood. -/
theorem exists_commonCores {Z : X → Disc X} {M T T' : Set X} (hM : M.Finite)
    (hZ : ∀ m ∈ M, m ∉ (𝓡∂ 2).boundary X → (Z m).centrePt = m) (hT : IsNet T) (hT' : IsNet T') (hMT : M ⊆ T) (hMT' : M ⊆ T')
    (hfaces : ∀ x ∉ T, Nonempty (connectedComponentIn Tᶜ x ≃ₜ ℝ × ℝ))
    (hfaces' : ∀ x ∉ T', Nonempty (connectedComponentIn T'ᶜ x ≃ₜ ℝ × ℝ)) :
    ∃ T₁ T₁' B O O₀ : Set X,
      (IsNet T₁ ∧ M ⊆ T₁ ∧ B ⊆ T₁ ∧ T₁ ∩ O₀ ⊆ B ∧ RelatedNear Z M T T₁ ∧
        ∀ x ∉ T₁, Nonempty (connectedComponentIn T₁ᶜ x ≃ₜ ℝ × ℝ)) ∧
      (IsNet T₁' ∧ M ⊆ T₁' ∧ B ⊆ T₁' ∧ T₁' ∩ O₀ ⊆ B ∧ RelatedNear Z M T' T₁' ∧
        ∀ x ∉ T₁', Nonempty (connectedComponentIn T₁'ᶜ x ≃ₜ ℝ × ℝ)) ∧
      IsNet B ∧ IsOpen O ∧ IsOpen O₀ ∧ closure O ⊆ O₀ ∧ frontier O ⊆ B ∧ frontier O₀ ⊆ B ∧
      M \ (𝓡∂ 2).boundary X ⊆ O ∧ M \ (𝓡∂ 2).boundary X ⊆ B ∧
      ∀ x ∉ O₀, ∃ U C : Set X, IsOpen U ∧ x ∈ U ∧ IsPreconnected C ∧ U \ O₀ ⊆ C ∧
        C ⊆ O₀ᶜ ∧ ¬ C ⊆ U := by
  classical
  obtain ⟨W, hW, hWd⟩ := hM.t2_separation
  -- one disc and two free directions at each interior mark
  have key : ∀ m : {m // m ∈ M ∧ m ∉ (𝓡∂ 2).boundary X}, ∃ (D : Disc X) (u t : ℝ),
      D.centrePt = m ∧ D.radius < D.centre 0 ∧ (D.carrier ⊆ W m ∧ D.chart = (Z m).chart ∧
        D.centre = (Z m).centre ∧ D.radius < (Z m).radius) ∧
      (∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar T D θ ∧ ∀ j, ∀ ρ ∈ Icc 0 D.radius,
        (dir (θ j ρ) ≠ dir u ∧ dir (θ j ρ) ≠ dir (u + π)) ∧ dir (θ j ρ) ≠ dir t) ∧
      (∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar T' D θ ∧ ∀ j, ∀ ρ ∈ Icc 0 D.radius,
        (dir (θ j ρ) ≠ dir u ∧ dir (θ j ρ) ≠ dir (u + π)) ∧ dir (θ j ρ) ≠ dir t) ∧
      dir t ≠ dir u ∧ dir t ≠ dir (u + π) := by
    rintro ⟨m, hm, hmb⟩
    obtain ⟨D₂, n, θ₂, hD₂, hs₂⟩ := hT.hasStar m (hMT hm)
    obtain ⟨θ, r₀, hr₀, hr₀Z, hs₀⟩ := hs₂.exists_star_in (Z m) ((hZ m hm hmb).trans hD₂.symm)
    set D₀ := (Z m).shrink (r₀ / 2) (half_pos hr₀) ((half_le_self hr₀.le).trans hr₀Z)
    have hD₀ : D₀.centrePt = m := hZ m hm hmb
    have hs : IsStar T D₀ θ := hs₀ _ _ _ (half_le_self hr₀.le)
    have hD₀lt : D₀.radius < (Z m).radius := (half_lt_self hr₀).trans_le hr₀Z
    obtain ⟨D₁, n', η, hD₁, hη⟩ := hT'.hasStar m (hMT' hm)
    obtain ⟨η', r₁, hr₁, hr₁D, hη'⟩ := hη.exists_star_in D₀ (hD₀.trans hD₁.symm)
    have hs' := hη' r₁ hr₁ hr₁D le_rfl
    obtain ⟨u, t, hu, hu', ht, htu, htu'⟩ := exists_free_angles
      (F := range (fun j => dir (θ j 0)) ∪ range fun j => dir (η' j 0))
      ((finite_range _).union (finite_range _))
    have hev : ∀ {k : ℕ} {φ : Fin k → ℝ → ℝ}, (∀ j, Continuous (φ j)) → ∀ v : Plane,
        v ∉ range (fun j => dir (φ j 0)) → ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ j, dir (φ j ρ) ≠ v :=
      fun hφ v hv => eventually_all.2 fun j =>
        (continuous_dir.comp (hφ j)).continuousAt.eventually_ne fun h => hv ⟨j, h⟩
    obtain ⟨e, he, hesub⟩ := Metric.eventually_nhds_iff.1
      (((hev hs.continuous _ fun h => hu (Or.inl h)).and
        ((hev hs.continuous _ fun h => hu' (Or.inl h)).and
          (hev hs.continuous _ fun h => ht (Or.inl h)))).and
      ((hev hs'.continuous _ fun h => hu (Or.inr h)).and
        ((hev hs'.continuous _ fun h => hu' (Or.inr h)).and
          (hev hs'.continuous _ fun h => ht (Or.inr h)))))
    obtain ⟨r₂, hr₂, hr₂D, hsub⟩ := D₀.exists_shrink_subset (U := W m)
      (hD₀.symm ▸ (hW m).2.mem_nhds (hW m).1)
    set r := min (min r₁ r₂) (e / 2)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos he)
    have hrle : r ≤ D₀.radius := ((min_le_left _ _).trans (min_le_left _ _)).trans hr₁D
    have hclose : ∀ ρ ∈ Icc 0 r, dist ρ 0 < e := fun ρ hρ => by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
      linarith [hρ.2.trans (min_le_right _ _)]
    refine ⟨D₀.shrink r hr hrle, u, t, hD₀, ?_,
      ⟨hsub r hr hrle ((min_le_left _ _).trans (min_le_right _ _)), rfl, rfl,
        hrle.trans_lt hD₀lt⟩,
      ⟨n, θ, hs.shrink hr hrle, fun j ρ hρ => ?_⟩,
      ⟨n', η', hη' r hr hrle ((min_le_left _ _).trans (min_le_left _ _)), fun j ρ hρ => ?_⟩,
      htu, htu'⟩
    · refine hrle.trans_lt (D₀.centred.resolve_left fun h => hmb ?_)
      rw [← hD₀]
      exact D₀.isBoundaryPoint_centrePt_iff.2 h
    · obtain ⟨⟨a, b, c⟩, -⟩ := hesub (hclose ρ hρ)
      exact ⟨⟨a j, b j⟩, c j⟩
    · obtain ⟨-, a, b, c⟩ := hesub (hclose ρ hρ)
      exact ⟨⟨a j, b j⟩, c j⟩
  choose D u t hDc hoff hDsub hθ hθ' htu using key
  have hfin : Finite {m // m ∈ M ∧ m ∉ (𝓡∂ 2).boundary X} :=
    (hM.subset fun m hm => hm.1).to_subtype
  have := Fintype.ofFinite {m // m ∈ M ∧ m ∉ (𝓡∂ 2).boundary X}
  set S := (Finset.univ : Finset {m // m ∈ M ∧ m ∉ (𝓡∂ 2).boundary X})
  have hdisj : ∀ i j, i ≠ j → Disjoint (D i).carrier (D j).carrier := fun i j hij =>
    (hWd i.2.1 j.2.1 fun h => hij (Subtype.ext h)).mono (hDsub i).1 (hDsub j).1
  have hMD : ∀ i, M ∩ (D i).carrier ⊆ {(D i).centrePt} := fun i x hx => by
    rw [mem_singleton_iff, hDc]
    by_contra hne
    exact (hWd hx.1 i.2.1 hne).notMem_of_mem_left (hW x).1 ((hDsub i).1 hx.2)
  have hnob : ∀ i, Disjoint ((𝓡∂ 2).boundary X) (D i).carrier := fun i =>
    disjoint_left.2 fun x hx h => (D i).not_isBoundaryPoint (hoff i) h hx
  -- both nets and the boundary
  have hgood : ∀ G : Set X, IsNet G → (∀ i, ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar G (D i) θ ∧
      ∀ j, ∀ ρ ∈ Icc 0 (D i).radius, (dir (θ j ρ) ≠ dir (u i) ∧ dir (θ j ρ) ≠ dir (u i + π)) ∧
        dir (θ j ρ) ≠ dir (t i)) → M ⊆ G →
      (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) →
      IsNet (graftAll D u S G) ∧ M ⊆ graftAll D u S G ∧
        RelatedNear Z M G (graftAll D u S G) ∧
        ∀ x ∉ graftAll D u S G,
          Nonempty (connectedComponentIn (graftAll D u S G)ᶜ x ≃ₜ ℝ × ℝ) := by
    intro G hG hst hMG hGf
    have hstar : ∀ i, (∃ (n : ℕ) (θ : Fin n → ℝ → ℝ),
        IsStar (G ∪ (D i).chord (u i) (D i).radius) (D i) θ) ∧
        G ∩ (D i).chord (u i) (D i).radius ⊆ {(D i).centrePt} := fun i => by
      obtain ⟨n, θ, hs, hfree⟩ := hst i
      obtain ⟨h1, h2⟩ := hs.union_chord (hoff i) fun j ρ hρ => (hfree j ρ hρ).1
      exact ⟨⟨_, _, h1⟩, h2⟩
    suffices h : ∀ Q : Finset {m // m ∈ M ∧ m ∉ (𝓡∂ 2).boundary X},
        RelatedNear Z M G (graftAll D u Q G) ∧ ∀ x ∉ graftAll D u Q G,
          Nonempty (connectedComponentIn (graftAll D u Q G)ᶜ x ≃ₜ ℝ × ℝ) by
      obtain ⟨h1, h2, -, -⟩ := graftAll_spec (S := S) hoff hdisj hG hMD fun i _ => hstar i
      exact ⟨h1, h2 hMG, h S⟩
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      rw [show graftAll D u ∅ G = G by simp [graftAll]]
      exact ⟨Relation.EqvGen.refl G, hGf⟩
    | insert i Q hiQ ih =>
      obtain ⟨hn, hMQ, hout, -⟩ :=
        graftAll_spec (S := Q) hoff hdisj hG hMD fun j _ => hstar j
      obtain ⟨-, -, -, hins⟩ :=
        graftAll_spec (S := insert i Q) hoff hdisj hG hMD fun j _ => hstar j
      rw [hins i (Finset.mem_insert_self i Q) Q fun j hj =>
        Finset.mem_erase.2
          ⟨fun (e : j = i) => hiQ (e ▸ hj), Finset.mem_insert_of_mem hj⟩]
      obtain ⟨n, θ, hs, hfree⟩ := hst i
      have hs' : IsStar (graftAll D u Q G) (D i) θ := hs.congr_inter (hout i hiQ).symm
      refine ⟨ih.1.trans _ _ _ (relatedNear_graft hn hs' (hoff i) (hMQ hMG) (hMD i) ?_ ?_
        (fun j ρ hρ => (hfree j ρ hρ).1) (fun j ρ hρ => (hfree j ρ hρ).2) (htu i)),
        planeFaces_graft hn.isClosed hs' (hoff i) ih.2⟩
      · rw [hDc]; exact i.2.1
      · rw [hDc]; exact (hDsub i).2
  obtain ⟨hn₁, hM₁, hr₁, hf₁⟩ := hgood T hT hθ hMT hfaces
  obtain ⟨hn₂, hM₂, hr₂, hf₂⟩ := hgood T' hT' hθ' hMT' hfaces'
  obtain ⟨hnB, -, -, -⟩ := graftAll_spec (D := D) (u := u) (S := S) (M := M)
    (G := (𝓡∂ 2).boundary X) hoff hdisj isNet_boundary hMD fun i _ => by
    refine ⟨⟨2, _, ((D i).isStar_chord (hoff i) (u i)).congr_inter ?_⟩,
      fun x hx => absurd (((D i).mem_chord_iff (hoff i) le_rfl).1 hx.2).1
        ((hnob i).notMem_of_mem_left hx.1)⟩
    rw [union_inter_distrib_right, (disjoint_iff_inter_eq_empty.1 (hnob i)), empty_union]
  have hB : ∀ {G : Set X}, IsNet G →
      graftAll D u S ((𝓡∂ 2).boundary X) ⊆ graftAll D u S G ∧
      graftAll D u S G ∩ (⋃ i ∈ S, (D i).half.openPart) ⊆
        graftAll D u S ((𝓡∂ 2).boundary X) := fun hG =>
    ⟨union_subset_union_left _ (sdiff_le_sdiff_right hG.boundary_subset), fun x hx =>
      hx.1.elim (fun h => absurd hx.2 h.2) Or.inr⟩
  refine ⟨graftAll D u S T, graftAll D u S T', graftAll D u S ((𝓡∂ 2).boundary X),
    ⋃ i ∈ S, (D i).quarter.openPart, ⋃ i ∈ S, (D i).half.openPart,
    ⟨hn₁, hM₁, (hB hT).1, (hB hT).2, hr₁, hf₁⟩, ⟨hn₂, hM₂, (hB hT').1, (hB hT').2, hr₂, hf₂⟩,
    hnB, isOpen_biUnion fun i _ => Disc.isOpen_openPart _,
    isOpen_biUnion fun i _ => Disc.isOpen_openPart _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [S.closure_biUnion]
    refine iUnion₂_mono fun i _ => (D i).quarter.closure_openPart_subset.trans fun x hx =>
      ⟨hx.1, (mem_closedBall.1 hx.2).trans_lt (show (D i).radius / 4 < (D i).radius / 2 by
        linarith [(D i).radius_pos])⟩
  · intro x hx
    have ho : IsOpen (⋃ i ∈ S, (D i).quarter.openPart) :=
      isOpen_biUnion fun i _ => Disc.isOpen_openPart _
    rw [ho.frontier_eq, S.closure_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
    refine Or.inr (mem_biUnion hi (Or.inr ?_))
    exact ((D i).quarter.openPart_union_rim.symm ▸
      (D i).quarter.closure_openPart_subset hxi).resolve_left fun h => hx.2 (mem_biUnion hi h)
  · intro x hx
    have ho : IsOpen (⋃ i ∈ S, (D i).half.openPart) :=
      isOpen_biUnion fun i _ => Disc.isOpen_openPart _
    rw [ho.frontier_eq, S.closure_biUnion] at hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
    refine Or.inr (mem_biUnion hi (Or.inl (Or.inl ?_)))
    exact ((D i).half.openPart_union_rim.symm ▸
      (D i).half.closure_openPart_subset hxi).resolve_left fun h => hx.2 (mem_biUnion hi h)
  · intro m hm
    refine mem_biUnion (Finset.mem_univ ⟨m, hm.1, hm.2⟩) ?_
    have h := (D ⟨m, hm.1, hm.2⟩).quarter.centrePt_mem_openPart
    rwa [show (D ⟨m, hm.1, hm.2⟩).quarter.centrePt = m from hDc _] at h
  · intro m hm
    refine Or.inr (mem_biUnion (Finset.mem_univ ⟨m, hm.1, hm.2⟩) (Or.inl (Or.inr
      (((D _).mem_chord_iff (hoff _) (half_le_self (D _).radius_pos.le)).2 ⟨?_, 0, ?_, ?_⟩))))
    · have h := (D ⟨m, hm.1, hm.2⟩).openPart_subset_carrier (D _).centrePt_mem_openPart
      rwa [show (D ⟨m, hm.1, hm.2⟩).centrePt = m from hDc _] at h
    · constructor <;> linarith [(D ⟨m, hm.1, hm.2⟩).radius_pos]
    · rw [polar_zero, ← (D ⟨m, hm.1, hm.2⟩).coord_centrePt,
        show (D ⟨m, hm.1, hm.2⟩).centrePt = m from hDc _]
  -- outside, near a point
  intro x hx
  by_cases hxr : ∃ i, x ∈ (D i).half.rim
  · obtain ⟨i, hi⟩ := hxr
    have hR := (D i).radius_pos
    set E := (D i).shrink (3 * (D i).radius / 4) (by linarith) (by linarith) with hE
    refine ⟨E.openPart, (fun q : ℝ × ℝ => (D i).coord.symm (polar (D i).centre q.1 q.2)) ''
      Icc ((D i).radius / 2) (3 * (D i).radius / 4) ×ˢ univ, E.isOpen_openPart,
      ⟨hi.1, (show dist ((D i).coord x) (D i).centre < 3 * (D i).radius / 4 by
        rw [show dist ((D i).coord x) (D i).centre = (D i).radius / 2 from mem_sphere.1 hi.2]
        linarith)⟩,
      (isPreconnected_Icc.prod isPreconnected_univ).image _ ((D i).continuousOn_symm_polar (hoff i)
        continuous_fst continuous_snd fun q hq => ?_), ?_, ?_, fun hsub => ?_⟩
    · rw [abs_of_nonneg (le_trans (by linarith) hq.1.1)]
      linarith [hq.1.2]
    · rintro y ⟨hyE, hyO⟩
      obtain ⟨a, ha⟩ := exists_polar_eq (D i).centre ((D i).coord y)
      refine ⟨(dist ((D i).coord y) (D i).centre, a), ⟨⟨?_, le_of_lt hyE.2⟩, mem_univ _⟩, ?_⟩
      · by_contra hlt
        exact hyO (mem_biUnion (Finset.mem_univ i) ⟨hyE.1, not_le.1 hlt⟩)
      · show (D i).coord.symm _ = y
        rw [ha]
        exact (D i).coord.left_inv (by rw [(D i).coord_source]; exact hyE.1)
    · rintro _ ⟨⟨ρ, a⟩, ⟨hρ, -⟩, rfl⟩ hO
      have hρ0 : 0 ≤ ρ := le_trans (by linarith) hρ.1
      obtain ⟨h1, h2⟩ := (D i).symm_mem (hoff i) (z := polar (D i).centre ρ a)
        (by rw [mem_closedBall, dist_polar, abs_of_nonneg hρ0]; linarith [hρ.2])
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hO
      by_cases hji : j = i
      · subst hji
        have h3 : dist ((D j).coord _) (D j).centre < (D j).radius / 2 := mem_ball.1 hj.2
        rw [h2, dist_polar, abs_of_nonneg hρ0] at h3
        linarith [hρ.1]
      · refine (hdisj j i hji).notMem_of_mem_left
          ((D j).openPart_subset_carrier ((D j).half_subset_openPart
            ((D j).half.openPart_subset_carrier hj))) ⟨h1, ?_⟩
        rw [mem_preimage, h2, mem_closedBall, dist_polar, abs_of_nonneg hρ0]
        linarith [hρ.2]
    · have h := hsub (mem_image_of_mem _ (mk_mem_prod
        (right_mem_Icc.2 (by linarith : (D i).radius / 2 ≤ 3 * (D i).radius / 4))
        (mem_univ (0 : ℝ))))
      obtain ⟨-, h2⟩ := (D i).symm_mem (hoff i)
        (z := polar (D i).centre (3 * (D i).radius / 4) 0)
        (by rw [mem_closedBall, dist_polar, abs_of_nonneg (by linarith)]; linarith)
      have h3 : dist ((D i).coord _) (D i).centre < 3 * (D i).radius / 4 := mem_ball.1 h.2
      rw [h2, dist_polar, abs_of_nonneg (by linarith)] at h3
      exact lt_irrefl _ h3
  · push Not at hxr
    obtain ⟨E, -, -, hE⟩ := Disc.exists_centred
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡∂ 2) (n := ∞) x)
      (mem_chart_source (EuclideanHalfSpace 2) x)
    obtain ⟨r, hr, hrE, hsub⟩ := E.exists_shrink_subset (U := (⋃ i ∈ S, (D i).half.carrier)ᶜ)
      (hE.symm ▸ (S.finite_toSet.isClosed_biUnion fun i _ =>
        (D i).half.isClosed_carrier).isOpen_compl.mem_nhds fun h => by
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
          exact ((D i).half.openPart_union_rim.symm ▸ hxi).elim
            (fun h => hx (mem_biUnion hi h)) (hxr i))
    set E' := E.shrink r hr hrE
    have hsub' := hsub r hr hrE le_rfl
    refine ⟨E'.openPart, E'.carrier, E'.isOpen_openPart,
      hE ▸ E'.centrePt_mem_openPart, E'.isPreconnected_carrier,
      fun y hy => E'.openPart_subset_carrier hy.1, fun y hy hyO => hsub' hy ?_, fun h => ?_⟩
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyO
      exact mem_biUnion hi ((D i).half.openPart_subset_carrier hyi)
    · obtain ⟨p, hp⟩ := E'.rim_nonempty
      exact (mem_ball.1 (h (E'.rim_subset_carrier hp)).2).ne (mem_sphere.1 hp.2)

end

end DefectTQFT.Net
