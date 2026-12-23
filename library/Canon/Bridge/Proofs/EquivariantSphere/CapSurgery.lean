/-
Surgery of a radial sphere along the cap over a curve of its trace.
-/
import Canon.Bridge.Proofs.EquivariantSphere.DiscSurgery
import Canon.Lemmas.Manifold3.EquivariantSphere.RegionCharts

/-!
# Surgery along a cap

Let a bad sphere agree near the rims of the tetrahedra with a partial fill of its trace: over the
filled curves it has their pieces, over the others open walls.  The cap over an unfilled curve all
of whose inner curves are filled meets the sphere in its rim.  Surgery along it gives a bad sphere
with a smaller trace or with one more piece.

## Main definitions

* `EquivariantSphere.IsPartlyFilled`: the spheres in question.

## Main results

* `EquivariantSphere.IsPartlyFilled.exists_step`: the surgery.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {V : Type*}

/-- A bad sphere which beyond the radii `ρ` consists of the pieces of the filled curves `Q` and
the walls over the other curves of its trace. -/
structure IsPartlyFilled (T : Set (Finset V)) (τ : Set (V → ℝ)) (q : Finset V → V → ℝ)
    (r : Finset V → Set (V → ℝ) → ℝ) (ρ : Finset V → ℝ) (Q : Set (Finset V × Set (V → ℝ)))
    (S : Set (V → ℝ)) : Prop where
  bad : IsBadSphere T S
  skeleton_eq : S ∩ skeleton T 3 = τ
  rho_mem : ∀ s ∈ T, ρ s ∈ Ico (0 : ℝ) 1
  rho_lt : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, ρ s < r s (curveAt τ s x)
  mem_iff : ∀ s ∈ T, ∀ t ∈ Ioc (ρ s) 1, ∀ x ∈ rim s, radial s t x ∈ S ↔
    (x ∈ τ ∧ (s, curveAt τ s x) ∉ Q) ∨
      ∃ y ∈ τ ∩ rim s, (s, curveAt τ s y) ∈ Q ∧ radial s t x ∈ piece τ q r s y

variable {T : Set (Finset V)} {τ : Set (V → ℝ)} {q : Finset V → V → ℝ}
  {r : Finset V → Set (V → ℝ) → ℝ} {ρ : Finset V → ℝ} {Q : Set (Finset V × Set (V → ℝ))}
  {S : Set (V → ℝ)} {s : Finset V} {x y z : V → ℝ} {t : ℝ}

/-- A piece in radial coordinates. -/
theorem radial_mem_piece_iff (hT : IsManifoldComplex T) (hd : IsFillData T τ q r) (hs : s ∈ T)
    (hy : y ∈ τ ∩ rim s) (ht : t ∈ Ioc (0 : ℝ) 1) (hx : x ∈ rim s) :
    radial s t x ∈ piece τ q r s y ↔
      (x ∈ curveAt τ s y ∧ r s (curveAt τ s y) ≤ t) ∨
        (x ∈ region s (curveAt τ s y) (q s) ∧ t = r s (curveAt τ s y)) := by
  constructor
  · intro h
    obtain ⟨t', ht', x', hx', he, hc⟩ := exists_radial_of_mem_piece hd hs hy h
    obtain ⟨rfl, rfl⟩ : t = t' ∧ x = x' := by
      rcases radial_eq_radial (hT.card_eq s hs) (hT.card_eq s hs) hx hx' ht
        ⟨(hd.depth_mem s hs y hy).1.trans_le ht'.1, ht'.2⟩ he.symm with
        ⟨h₁, h₂, h₃⟩ | ⟨-, h₂, h₃⟩
      exacts [⟨h₁.trans h₂.symm, h₃⟩, ⟨h₂, h₃⟩]
    exact hc.imp (fun hc => ⟨hc, ht'.1⟩) fun hc => ⟨hc.2, hc.1⟩
  · rintro (⟨hc, ht'⟩ | ⟨hc, rfl⟩)
    exacts [Or.inl ⟨t, ⟨ht', ht.2⟩, x, hc, rfl⟩, Or.inr ⟨x, hc, rfl⟩]

/-- Of two curves whose regions meet, one has the smaller region. -/
theorem IsTrace.ssubset_of_mem_regions (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) (hy : y ∈ τ ∩ rim s)
    (hne : curveAt τ s x ≠ curveAt τ s y) (hzx : z ∈ region s (curveAt τ s x) (q s))
    (hzy : z ∈ region s (curveAt τ s y) (q s)) :
    (region s (curveAt τ s y) (q s) ⊂ region s (curveAt τ s x) (q s) ∧ z ∉ curveAt τ s x) ∨
      (region s (curveAt τ s x) (q s) ⊂ region s (curveAt τ s y) (q s) ∧ z ∉ curveAt τ s y) := by
  rcases hτ.region_cases hT hs hx hy (hd.marker_mem s hs) with h | h | h | h
  · exact absurd h hne
  · refine Or.inr ⟨(h.trans sdiff_subset).ssubset_of_ne fun he => ?_, (h hzx).2⟩
    exact (h (he ▸ curveAt_subset_region τ s y (q s) (mem_curveAt hy))).2 (mem_curveAt hy)
  · refine Or.inl ⟨(h.trans sdiff_subset).ssubset_of_ne fun he => ?_, (h hzy).2⟩
    exact (h (he ▸ curveAt_subset_region τ s x (q s) (mem_curveAt hx))).2 (mem_curveAt hx)
  · exact (disjoint_left.1 h hzx hzy).elim

/-- The cap over a curve is a disc of the polyhedron, flat inside. -/
theorem exists_cap (hT : IsManifoldComplex T) (hτ : IsTrace T τ) (hd : IsFillData T τ q r)
    (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) :
    ∃ D : closedBall (0 : E2) 1 → polyhedron T, IsEmbedding D ∧
      Subtype.val '' range D =
        radial s (r s (curveAt τ s x)) '' region s (curveAt τ s x) (q s) ∧
      Subtype.val '' (D '' {p | ‖(p : E2)‖ = 1}) =
        radial s (r s (curveAt τ s x)) '' curveAt τ s x ∧
      (∀ p ∈ range D, p ∉ D '' {p | ‖(p : E2)‖ = 1} → ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T,
        IsOpenEmbedding ψ ∧ ψ 0 = p ∧ ∀ v, ψ v ∈ range D ↔ v.1.2 = 0) := by
  obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
  obtain ⟨d, hdi, hdr, hdc⟩ := hτ.exists_region_disc hT hs hx (hd.marker_mem s hs)
  set a := r s (curveAt τ s x)
  have hmem : ∀ p, d p ∈ rim s := fun p => (hdr.subset (mem_range_self p)).1
  let D : closedBall (0 : E2) 1 → polyhedron T := fun p =>
    radialPoint hs (⟨a, h0, h1⟩, ⟨d p, hmem p⟩)
  have hD : IsEmbedding D := (isOpenEmbedding_radial hT hs).isEmbedding.comp
    ((isEmbedding_prodMkRight _).comp (IsEmbedding.of_comp (hdi.continuous.subtype_mk _)
      continuous_subtype_val hdi))
  have hval : Subtype.val ∘ D = radial s a ∘ d := rfl
  refine ⟨D, hD, by rw [← range_comp, hval, range_comp, hdr],
    by rw [← image_comp, hval, image_comp, hdc], ?_⟩
  rintro _ ⟨p, rfl⟩ hp
  obtain ⟨g, hg, hg0, hgR⟩ := exists_inner_chart (hT.card_eq s hs)
    (show q s ∈ rim s \ curveAt τ s x from ⟨(hd.marker_mem s hs).1,
      fun h => (hd.marker_mem s hs).2 (curveAt_subset _ _ _ h).1⟩)
    (hdr.subset (mem_range_self p)) fun hc => hp (by
      obtain ⟨p', hp', he⟩ := hdc.superset hc
      exact hdi.injective he ▸ mem_image_of_mem D hp')
  obtain ⟨σ₁, hσ₁, hmono, hσ₁0, hbd⟩ := exists_shrink_line (lt_min h0 (sub_pos.2 h1))
  have hι : ∀ u, a + σ₁ u ∈ Ioo (0 : ℝ) 1 := fun u => by
    have := abs_lt.1 (hbd u)
    have := min_le_left a (1 - a)
    have := min_le_right a (1 - a)
    constructor <;> linarith
  let ι : ℝ → Ioo (0 : ℝ) 1 := fun u => ⟨a + σ₁ u, hι u⟩
  have hι' : IsOpenEmbedding ι :=
    IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
      ((Homeomorph.addLeft a).isOpenEmbedding.comp hσ₁)
  let rot : (ℝ × ℝ) × ℝ ≃ₜ ℝ × (ℝ × ℝ) :=
    { toFun := fun v => (v.1.2, (v.1.1, v.2))
      invFun := fun w => ((w.2.1, w.1), w.2.2) }
  refine ⟨fun v => radialPoint hs (Prod.map ι g (rot v)),
    (isOpenEmbedding_radial hT hs).comp ((hι'.prodMap hg).comp rot.isOpenEmbedding),
    Subtype.ext ?_, fun v => ⟨?_, fun hv => ?_⟩⟩
  · show radial s (a + σ₁ 0) (g 0 : V → ℝ) = radial s a (d p)
    rw [hσ₁0, add_zero, hg0]
  · rintro ⟨p', he⟩
    have := congrArg Prod.fst ((isOpenEmbedding_radial hT hs).injective he)
    exact hmono.injective ((left_eq_add.1 (congrArg Subtype.val this)).trans hσ₁0.symm)
  · obtain ⟨p', hp'⟩ := hdr.superset (hgR (rot v).2)
    refine ⟨p', Subtype.ext ?_⟩
    show radial s a (d p') = radial s (a + σ₁ v.1.2) (g (rot v).2 : V → ℝ)
    rw [hp', hv, hσ₁0, add_zero]

namespace IsPartlyFilled

/-- The cap over a curve with filled inner curves meets the sphere in its rim. -/
theorem mem_cap_iff (hP : IsPartlyFilled T τ q r ρ Q S) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s)
    (hxQ : (s, curveAt τ s x) ∉ Q)
    (hinner : ∀ y ∈ τ ∩ rim s,
      region s (curveAt τ s y) (q s) ⊂ region s (curveAt τ s x) (q s) → (s, curveAt τ s y) ∈ Q)
    (hz : z ∈ region s (curveAt τ s x) (q s)) :
    radial s (r s (curveAt τ s x)) z ∈ S ↔ z ∈ curveAt τ s x := by
  obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
  rw [hP.mem_iff s hs _ ⟨hP.rho_lt s hs x hx, h1.le⟩ z hz.1]
  constructor
  · rintro (⟨hzτ, hzQ⟩ | ⟨y, hy, hyQ, hp⟩)
    · by_contra hc
      have hne : curveAt τ s x ≠ curveAt τ s z := fun e => hc (e ▸ mem_curveAt ⟨hzτ, hz.1⟩)
      rcases hτ.ssubset_of_mem_regions hT hd hs hx ⟨hzτ, hz.1⟩ hne hz
        (curveAt_subset_region _ _ _ _ (mem_curveAt ⟨hzτ, hz.1⟩)) with ⟨h, -⟩ | ⟨-, h⟩
      exacts [hzQ (hinner z ⟨hzτ, hz.1⟩ h), h (mem_curveAt ⟨hzτ, hz.1⟩)]
    · have hne : curveAt τ s x ≠ curveAt τ s y := fun e => hxQ (e ▸ hyQ)
      have hp' := (radial_mem_piece_iff hT hd hs hy ⟨h0, h1.le⟩ hz.1).1 hp
      have hzy : z ∈ region s (curveAt τ s y) (q s) :=
        hp'.elim (fun h => curveAt_subset_region _ _ _ _ h.1) fun h => h.1
      rcases hτ.ssubset_of_mem_regions hT hd hs hx hy hne hz hzy with ⟨h, -⟩ | ⟨h, hnc⟩
      · have hlt := hd.depth_lt s hs y hy x hx h
        rcases hp' with ⟨-, h'⟩ | ⟨-, h'⟩
        exacts [(hlt.not_ge h').elim, (hlt.ne h').elim]
      · rcases hp' with ⟨h', -⟩ | ⟨-, h'⟩
        exacts [(hnc h').elim, ((hd.depth_lt s hs x hx y hy h).ne' h').elim]
  · intro hc
    exact Or.inl ⟨(curveAt_subset _ _ _ hc).1, by rwa [← curveAt_eq_of_mem_curveAt hc]⟩

/-- Beyond the bound the pieces lie in the sphere. -/
theorem piece_subset (hP : IsPartlyFilled T τ q r ρ Q S) (hd : IsFillData T τ q r) (hs : s ∈ T)
    (hy : y ∈ τ ∩ rim s) (hyQ : (s, curveAt τ s y) ∈ Q) : piece τ q r s y ⊆ S := fun p hp => by
  obtain ⟨t, ht, z, hz, rfl, -⟩ := exists_radial_of_mem_piece hd hs hy hp
  exact (hP.mem_iff s hs t ⟨(hP.rho_lt s hs y hy).trans_le ht.1, ht.2⟩ z hz).2
    (Or.inr ⟨y, hy, hyQ, hp⟩)

/-- Near a point of the circle on the sphere there are coordinates in which the sphere is the
plane of the wall and the cap stands on it as a half plane. -/
theorem exists_rim_coordinates (hP : IsPartlyFilled T τ q r ρ Q S) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s)
    (hxQ : (s, curveAt τ s x) ∉ Q)
    (hinner : ∀ y ∈ τ ∩ rim s,
      region s (curveAt τ s y) (q s) ⊂ region s (curveAt τ s x) (q s) → (s, curveAt τ s y) ∈ Q)
    (hz : z ∈ curveAt τ s x) :
    ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T, IsOpenEmbedding ψ ∧
      (ψ 0 : V → ℝ) = radial s (r s (curveAt τ s x)) z ∧
      (∀ v, (ψ v : V → ℝ) ∈ S ↔ v.1.2 = 0) ∧
      (∀ v, (ψ v : V → ℝ) ∈ radial s (r s (curveAt τ s x)) '' region s (curveAt τ s x) (q s) ↔
        v.1.1 = 0 ∧ 0 ≤ v.1.2) ∧
      ∀ v, v.1.2 = 0 → v.1.1 ≠ 0 → ∃ t ∈ Ioo (ρ s) 1, t ≠ r s (curveAt τ s x) ∧
        ∃ w ∈ curveAt τ s x, (ψ v : V → ℝ) = radial s t w := by
  obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
  set a := r s (curveAt τ s x)
  have hρ := hP.rho_lt s hs x hx
  have hρ0 := (hP.rho_mem s hs).1
  obtain ⟨φ, hφ, hφ0, hφτ, hφc, hφR⟩ :=
    hτ.exists_side_chart hT hs hx (hd.marker_mem s hs) hz
  obtain ⟨σ₁, hσ₁, hmono₁, hσ₁0, hbd₁⟩ := exists_shrink_line (lt_min (sub_pos.2 hρ) (sub_pos.2 h1))
  have hι : ∀ u, a + σ₁ u ∈ Ioo (ρ s) 1 := fun u => by
    have := abs_lt.1 (hbd₁ u)
    have := min_le_left (a - ρ s) (1 - a)
    have := min_le_right (a - ρ s) (1 - a)
    constructor <;> linarith
  let ι : ℝ → Ioo (0 : ℝ) 1 := fun u => ⟨a + σ₁ u, hρ0.trans_lt (hι u).1, (hι u).2⟩
  have hι' : IsOpenEmbedding ι :=
    IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
      ((Homeomorph.addLeft a).isOpenEmbedding.comp hσ₁)
  let rot : (ℝ × ℝ) × ℝ ≃ₜ ℝ × (ℝ × ℝ) :=
    { toFun := fun v => (v.1.1, (v.2, v.1.2))
      invFun := fun w => ((w.1, w.2.2), w.2.1) }
  let ψ₀ : (ℝ × ℝ) × ℝ → polyhedron T := fun v => radialPoint hs (Prod.map ι φ (rot v))
  have hψ₀ : IsOpenEmbedding ψ₀ :=
    (isOpenEmbedding_radial hT hs).comp ((hι'.prodMap hφ).comp rot.isOpenEmbedding)
  have hval : ∀ v, (ψ₀ v : V → ℝ) = radial s (a + σ₁ v.1.1) (φ (v.2, v.1.2)) := fun v => rfl
  -- the filled pieces stay away from the point
  set F := ⋃ b ∈ {b ∈ Q | b.1 = s ∧ ∃ y ∈ τ ∩ rim s, curveAt τ s y = b.2},
    image2 (radial s) (Icc (r s b.2) 1) b.2 ∪ radial s (r s b.2) '' region s b.2 (q s)
  have hF : IsClosed F := by
    refine (Set.Finite.isCompact_biUnion ?_ ?_).isClosed
    · refine (hτ.finite_pairs hT).subset ?_
      rintro ⟨b₁, b₂⟩ ⟨-, hb, y, hy, hy'⟩
      obtain rfl : b₁ = s := hb
      exact ⟨hs, y, hy, hy'⟩
    · rintro ⟨b₁, b₂⟩ ⟨-, hb, y, hy, hy'⟩
      obtain rfl : b₁ = s := hb
      obtain rfl : curveAt τ b₁ y = b₂ := hy'
      exact hτ.isCompact_piece hT hd hs hy
  have hF0 : (ψ₀ 0 : V → ℝ) ∉ F := by
    intro h
    obtain ⟨⟨b₁, b₂⟩, ⟨hbQ, hb, y, hy, hy'⟩, hp⟩ := mem_iUnion₂.1 h
    obtain rfl : b₁ = s := hb
    obtain rfl : curveAt τ b₁ y = b₂ := hy'
    have hne : curveAt τ b₁ x ≠ curveAt τ b₁ y := fun e => hxQ (e ▸ hbQ)
    replace hp : radial b₁ a z ∈ piece τ q r b₁ y := by
      simpa [hval, hσ₁0, Prod.mk_zero_zero, hφ0, piece] using hp
    have hp' := (radial_mem_piece_iff hT hd hs hy ⟨h0, h1.le⟩ (curveAt_subset _ _ _ hz).2).1 hp
    have hzy : z ∈ region b₁ (curveAt τ b₁ y) (q b₁) :=
      hp'.elim (fun h => curveAt_subset_region _ _ _ _ h.1) fun h => h.1
    rcases hτ.ssubset_of_mem_regions hT hd hs hx hy hne (curveAt_subset_region _ _ _ _ hz) hzy with
      ⟨-, hnc⟩ | ⟨h, hnc⟩
    · exact hnc hz
    · rcases hp' with ⟨h', -⟩ | ⟨-, h'⟩
      exacts [hnc h', (hd.depth_lt b₁ hs x hx y hy h).ne' h']
  obtain ⟨σ, hσ, hmono, hσ0, hin⟩ :=
    exists_shrink (hF.isOpen_compl.preimage (continuous_subtype_val.comp hψ₀.continuous)) hF0
  have hz0 : ∀ {u : ℝ}, σ u = 0 ↔ u = 0 := fun {u} =>
    ⟨fun h => hmono.injective (h.trans hσ0.symm), fun h => h ▸ hσ0⟩
  have hσ₁z : ∀ {u : ℝ}, σ₁ (σ u) = 0 ↔ u = 0 := fun {u} =>
    ⟨fun h => hz0.1 (hmono₁.injective (h.trans hσ₁0.symm)), fun h => by rw [h, hσ0, hσ₁0]⟩
  refine ⟨ψ₀ ∘ Prod.map (Prod.map σ σ) σ, hψ₀.comp ((hσ.prodMap hσ).prodMap hσ), ?_,
    fun v => ?_, fun v => ?_, fun v hv2 hv1 => ?_⟩
  · simp [hval, hσ0, hσ₁0, Prod.mk_zero_zero, hφ0]
  all_goals simp only [Function.comp_apply, hval, Prod.map]
  · rw [hP.mem_iff s hs _ ⟨(hι _).1, (hι _).2.le⟩ _ (φ _).2, hφτ]
    constructor
    · rintro (⟨h, -⟩ | ⟨y, hy, hyQ, hp⟩)
      · exact hz0.1 h
      · exact absurd (mem_iUnion₂.2 ⟨(s, curveAt τ s y), ⟨hyQ, rfl, y, hy, rfl⟩, hp⟩) (hin v)
    · intro h
      refine Or.inl ⟨hz0.2 h, ?_⟩
      rwa [← curveAt_eq_of_mem_curveAt (hφc (σ v.2, σ v.1.2) (hz0.2 h))]
  · constructor
    · rintro ⟨w, hw, he⟩
      obtain ⟨h₁, h₂⟩ : a = a + σ₁ (σ v.1.1) ∧ w = φ (σ v.2, σ v.1.2) := by
        rcases radial_eq_radial (hT.card_eq s hs) (hT.card_eq s hs) hw.1 (φ _).2 ⟨h0, h1.le⟩
          ⟨hρ0.trans_lt (hι _).1, (hι _).2.le⟩ he with ⟨h₁, h₂, h₃⟩ | ⟨-, h₂, h₃⟩
        exacts [⟨h₁.trans h₂.symm, h₃⟩, ⟨h₂, h₃⟩]
      refine ⟨hσ₁z.1 (left_eq_add.1 h₁), le_of_not_gt fun h => ?_⟩
      exact ((hφR _).1 (h₂ ▸ hw)).not_gt (hσ0 ▸ hmono h)
    · rintro ⟨hv1, hv2⟩
      exact ⟨_, (hφR _).2 (hσ0 ▸ hmono.monotone hv2), by rw [hσ₁z.2 hv1, add_zero]⟩
  · exact ⟨_, hι _, fun h => hv1 (hσ₁z.1 (add_eq_left.1 h)), _, hφc _ (hz0.2 hv2), rfl⟩

/-- **The surgery**: along the cap over an unfilled curve with filled inner curves it gives a bad
sphere with a proper part of the trace or with this curve filled. -/
theorem exists_step (hP : IsPartlyFilled T τ q r ρ Q S) (hT : IsManifoldComplex T)
    (hτ : IsTrace T τ) (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s)
    (hxQ : (s, curveAt τ s x) ∉ Q)
    (hinner : ∀ y ∈ τ ∩ rim s,
      region s (curveAt τ s y) (q s) ⊂ region s (curveAt τ s x) (q s) → (s, curveAt τ s y) ∈ Q) :
    (∃ σ ⊆ τ, σ ≠ τ ∧ IsClosed σ ∧ IsClosed (τ \ σ) ∧
      ∃ S', IsBadSphere T S' ∧ IsRadialNear T S' σ) ∨
      ∃ S', IsPartlyFilled T τ q r ρ (insert (s, curveAt τ s x) Q) S' := by
  obtain ⟨h0, h1⟩ := hd.depth_mem s hs x hx
  set a := r s (curveAt τ s x) with ha
  obtain ⟨c, hc, hcS, hcb⟩ := hP.bad
  have hmem : ∀ w : polyhedron T, (w : V → ℝ) ∈ S ↔ w ∈ range fun u => c (u, 0) := fun w => by
    rw [← hcS]
    exact Subtype.val_injective.mem_set_image
  obtain ⟨D, hD, hDR, hDC, hDin⟩ := exists_cap hT hτ hd hs hx
  set C := D '' {p | ‖(p : E2)‖ = 1} with hC
  have hDS : range D ∩ (range fun u => c (u, 0)) = C := by
    ext w
    have hw : ∀ {A : Set (polyhedron T)} {B : Set (V → ℝ)}, Subtype.val '' A = B →
        (w ∈ A ↔ (w : V → ℝ) ∈ B) := fun h => h ▸ Subtype.val_injective.mem_set_image.symm
    rw [mem_inter_iff, ← hmem, hw hDR, hw hDC]
    constructor
    · rintro ⟨⟨z, hz, he⟩, hzS⟩
      exact ⟨z, (hP.mem_cap_iff hT hτ hd hs hx hxQ hinner hz).1 (he ▸ hzS), he⟩
    · rintro ⟨z, hz, he⟩
      have hzR := curveAt_subset_region τ s x (q s) hz
      exact ⟨⟨z, hzR, he⟩, he ▸ (hP.mem_cap_iff hT hτ hd hs hx hxQ hinner hzR).2 hz⟩
  have hrim : ∀ p ∈ C, ∃ z ∈ curveAt τ s x, radial s a z = p := fun p hp =>
    hDC.subset (mem_image_of_mem _ hp)
  obtain ⟨e, e', he, he', hun, hint, -, he'C, c', hc', hc'R, hc'b⟩ :=
    exists_surgery hc hcb hD hDS hDin fun p hp => by
      obtain ⟨z, hz, hzp⟩ := hrim p hp
      obtain ⟨ψ, hψ, hψ0, hψS, hψD, -⟩ :=
        hP.exists_rim_coordinates hT hτ hd hs hx hxQ hinner hz
      refine ⟨ψ, hψ, Subtype.ext (hψ0.trans hzp), fun v => (hmem _).symm.trans (hψS v),
        fun v => ?_⟩
      rw [← hψD v, ← hDR, Subtype.val_injective.mem_set_image]
  set E := Subtype.val '' range e with hEdef
  set E' := Subtype.val '' range e' with hE'def
  set Cs := radial s a '' curveAt τ s x with hCs
  set Ds := radial s a '' region s (curveAt τ s x) (q s) with hDs
  set S' := Ds ∪ E with hS'
  have hEE : E ∪ E' = S := by rw [hEdef, hE'def, ← image_union, hun, hcS]
  have hEint : E ∩ E' = Cs := by rw [← image_inter Subtype.val_injective, hint, hDC]
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hEc : IsClosed E :=
    ((isCompact_range he.continuous).image continuous_subtype_val).isClosed
  have hE'c : IsClosed E' :=
    ((isCompact_range he'.continuous).image continuous_subtype_val).isClosed
  have hbad : IsBadSphere T S' := ⟨c', hc', by rw [hc'R, image_union, hDR], hc'b⟩
  -- rays off the circle
  have hoff : ∀ {s' u z}, s' ∈ T → u ∈ Ioc (0 : ℝ) 1 → z ∈ rim s' → radial s' u z ∈ Cs →
      s' = s ∧ u = a ∧ z ∈ curveAt τ s x := by
    rintro s' u z hs' hu hz ⟨w, hw, he⟩
    rcases radial_eq_radial (hT.card_eq s hs) (hT.card_eq s' hs') (curveAt_subset _ _ _ hw).2 hz
      ⟨h0, h1.le⟩ hu he with ⟨h, -, -⟩ | ⟨rfl, rfl, rfl⟩
    exacts [absurd h h1.ne, ⟨rfl, rfl, hw⟩]
  have hτC : ∀ z ∈ τ, z ∉ Cs := by
    rintro z hz ⟨w, hw, rfl⟩
    exact radial_notMem_skeleton hT hs (curveAt_subset _ _ _ hw).2 h0.le h1 (hτ.subset_skeleton hz)
  have hτS : τ ⊆ S := fun z hz => (hP.skeleton_eq.superset hz).1
  -- a connected part of the sphere off the circle follows its point of the trace
  have side : ∀ P : Set (V → ℝ), IsPreconnected P → P ⊆ S → Disjoint P Cs → ∀ z ∈ P, z ∈ τ →
      (z ∈ E → P ⊆ E) ∧ (z ∉ E → Disjoint P E) := by
    intro P hPc hPS hPd z hzP hzτ
    rcases NormalSurfaces.subset_or_subset_of_sides hPc hEc hE'c (hPS.trans hEE.superset)
      hEint.subset hPd with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨fun _ => h, fun hz => absurd (h hzP) hz⟩
    · exact ⟨fun hz => absurd hz (disjoint_left.1 h' hzP), fun _ => h'⟩
  have hσ'c : IsClosed (τ \ (τ ∩ E)) := by
    have h : τ \ (τ ∩ E) = τ ∩ E' := by
      ext z
      exact ⟨fun ⟨hz, hn⟩ => ⟨hz, (hEE.superset (hτS hz)).resolve_left fun h => hn ⟨hz, h⟩⟩,
        fun ⟨hz, hz'⟩ => ⟨hz, fun h => hτC z hz (hEint.subset ⟨h.2, hz'⟩)⟩⟩
    rw [h]
    exact hτ.isCompact.isClosed.inter hE'c
  have hES : E ⊆ S := subset_union_left.trans hEE.subset
  have hskel : S' ∩ skeleton T 3 = τ ∩ E := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩ | hz, hzk⟩
      · exact absurd hzk (radial_notMem_skeleton hT hs hw.1 h0.le h1)
      · exact ⟨hP.skeleton_eq.subset ⟨hES hz, hzk⟩, hz⟩
    · exact fun hz => ⟨Or.inr hz.2, hτ.subset_skeleton hz.1⟩
  -- the rays through the trace
  have hseg : ∀ {s' t z}, s' ∈ T → ρ s' < t → t ≤ 1 → z ∈ τ ∩ rim s' →
      (∀ u ∈ Icc t 1, radial s' u z ∈ S) → (s' = s → z ∈ curveAt τ s x → a < t) →
      (z ∈ E → radial s' t z ∈ E) ∧ (z ∉ E → radial s' t z ∉ E) := by
    intro s' t z hs' hρt ht hz hSu havoid
    obtain ⟨h, h'⟩ := side ((fun u => radial s' u z) '' Icc t 1)
      (isPreconnected_Icc.image _ ((continuous_radial s').comp
        (continuous_id.prodMk continuous_const)).continuousOn)
      (by rintro _ ⟨u, hu, rfl⟩; exact hSu u hu)
      (disjoint_left.2 (by
        rintro _ ⟨u, hu, rfl⟩ hC'
        obtain ⟨rfl, rfl, hzc⟩ := hoff hs'
          ⟨(hP.rho_mem s' hs').1.trans_lt (hρt.trans_le hu.1), hu.2⟩ hz.2 hC'
        exact (havoid rfl hzc).not_ge hu.1))
      z ⟨1, ⟨ht, le_rfl⟩, radial_one s' z⟩ hz.1
    exact ⟨fun he => h he (mem_image_of_mem _ ⟨le_rfl, ht⟩),
      fun he => disjoint_left.1 (h' he) (mem_image_of_mem _ ⟨le_rfl, ht⟩)⟩
  by_cases hall : τ ∩ E = τ
  swap
  · refine Or.inl ⟨τ ∩ E, inter_subset_left, hall, hτ.isCompact.isClosed.inter hEc, hσ'c, S', hbad,
      hskel, fun s' hs' => ?_⟩
    obtain ⟨m, hm, hmax⟩ : ∃ m ∈ Ico (0 : ℝ) 1, ρ s' ≤ m ∧
        ∀ y ∈ τ ∩ rim s', r s' (curveAt τ s' y) ≤ m := by
      classical
      let A := insert (ρ s') ((hτ.finite_curves hT hs').toFinset.image (r s'))
      refine ⟨A.max' (Finset.insert_nonempty _ _), ⟨(hP.rho_mem s' hs').1.trans
          (Finset.le_max' A _ (Finset.mem_insert_self _ _)), (Finset.max'_lt_iff _ _).2 ?_⟩,
        Finset.le_max' A _ (Finset.mem_insert_self _ _), fun y hy => Finset.le_max' A _ ?_⟩
      · simp only [A, Finset.forall_mem_insert, Finset.forall_mem_image, Set.Finite.mem_toFinset]
        refine ⟨(hP.rho_mem s' hs').2, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact (hd.depth_mem s' hs' y hy).2
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          ((hτ.finite_curves hT hs').mem_toFinset.2 ⟨y, hy, rfl⟩))
    refine ⟨m, hm, fun t ht z hz => ?_⟩
    have hrt : ∀ y ∈ τ ∩ rim s', r s' (curveAt τ s' y) < t := fun y hy =>
      (hmax.2 y hy).trans_lt ht.1
    have htρ : ρ s' < t := hmax.1.trans_lt ht.1
    have hSiff : ∀ u ∈ Icc t 1, radial s' u z ∈ S ↔ z ∈ τ := by
      intro u hu
      have hu0 : u ∈ Ioc (0 : ℝ) 1 := ⟨(hm.1.trans_lt ht.1).trans_le hu.1, hu.2⟩
      rw [hP.mem_iff s' hs' u ⟨htρ.trans_le hu.1, hu.2⟩ z hz]
      constructor
      · rintro (⟨h, -⟩ | ⟨y, hy, -, hp⟩)
        · exact h
        · rcases (radial_mem_piece_iff hT hd hs' hy hu0 hz).1 hp with ⟨h, -⟩ | ⟨-, h⟩
          · exact (curveAt_subset _ _ _ h).1
          · exact absurd h ((hrt y hy).trans_le hu.1).ne'
      · intro h
        by_cases hQ : (s', curveAt τ s' z) ∈ Q
        · exact Or.inr ⟨z, ⟨h, hz⟩, hQ, (radial_mem_piece_iff hT hd hs' ⟨h, hz⟩ hu0 hz).2
            (Or.inl ⟨mem_curveAt ⟨h, hz⟩, ((hrt z ⟨h, hz⟩).trans_le hu.1).le⟩)⟩
        · exact Or.inl ⟨h, hQ⟩
    have hseg' : z ∈ τ → (z ∈ E → radial s' t z ∈ E) ∧ (z ∉ E → radial s' t z ∉ E) := fun h =>
      hseg hs' htρ ht.2 ⟨h, hz⟩ (fun u hu => (hSiff u hu).2 h) fun e hc => by
        subst e
        exact hrt x hx
    constructor
    · rintro (⟨w, hw, he⟩ | hE)
      · obtain ⟨h, -, -⟩ | h := radial_eq_radial (hT.card_eq s hs) (hT.card_eq s' hs') hw.1 hz
          ⟨h0, h1.le⟩ ⟨hm.1.trans_lt ht.1, ht.2⟩ he
        · exact absurd h h1.ne
        · obtain ⟨rfl, h, -⟩ := h
          exact absurd h (hrt x hx).ne
      · have hzτ := (hSiff t ⟨le_rfl, ht.2⟩).1 (hES hE)
        exact ⟨hzτ, by_contra fun hn => (hseg' hzτ).2 hn hE⟩
    · exact fun h => Or.inr ((hseg' h.1).1 h.2)
  -- all of the trace is kept: the curve gets filled
  have hτE : ∀ z ∈ τ, z ∈ E := fun z hz => (hall.superset hz).2
  refine Or.inr ⟨S', hbad, hskel.trans hall, hP.rho_mem, hP.rho_lt, fun s' hs' t ht z hz => ?_⟩
  have ht0 : t ∈ Ioc (0 : ℝ) 1 := ⟨(hP.rho_mem s' hs').1.trans_lt ht.1, ht.2⟩
  -- below the circle the wall lies on the other side
  have hin : ∀ {t z}, t ∈ Ioo (ρ s) a → z ∈ curveAt τ s x → radial s t z ∉ E := by
    intro t z ht hz hE
    set P := (fun w : ℝ × (V → ℝ) => radial s w.1 w.2) '' (Ioo (ρ s) a ×ˢ curveAt τ s x) with hPd
    have hPS : P ⊆ S ∧ Disjoint P Cs := by
      constructor
      · rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
        exact (hP.mem_iff s hs u ⟨hu.1, hu.2.le.trans h1.le⟩ w (curveAt_subset _ _ _ hw).2).2
          (Or.inl ⟨(curveAt_subset _ _ _ hw).1, by rwa [← curveAt_eq_of_mem_curveAt hw]⟩)
      · refine disjoint_left.2 ?_
        rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hC'
        exact hu.2.ne (hoff hs ⟨(hP.rho_mem s hs).1.trans_lt hu.1, hu.2.le.trans h1.le⟩
          (curveAt_subset _ _ _ hw).2 hC').2.1
    have hPE : P ⊆ E := by
      rcases NormalSurfaces.subset_or_subset_of_sides
        ((isPreconnected_Ioo.prod isPreconnected_connectedComponentIn).image _
          (continuous_radial s).continuousOn) hEc hE'c (hPS.1.trans hEE.superset) hEint.subset
        hPS.2 with ⟨h, -⟩ | ⟨-, h⟩
      · exact h
      · exact absurd hE (disjoint_left.1 h ⟨(t, z), ⟨ht, hz⟩, rfl⟩)
    -- the other disc reaches the circle next to the walls
    obtain ⟨ψ, hψ, hψ0, hψS, hψD, hψw⟩ :=
      hP.exists_rim_coordinates hT hτ hd hs hx hxQ hinner (mem_curveAt hx)
    have hp : ψ 0 ∈ range e' ∧ ψ 0 ∈ C := by
      have : ψ 0 ∈ C := by
        rw [← Subtype.val_injective.mem_set_image, hDC, hψ0]
        exact mem_image_of_mem _ (mem_curveAt hx)
      exact ⟨(hint.superset this).2, this⟩
    obtain ⟨_, ⟨v, rfl⟩, hve', hvC⟩ := mem_closure_iff.1
      (range_subset_closure_inside he' hp.1) _ hψ.isOpen_range (mem_range_self 0)
    rw [he'C] at hvC
    have hvS : (ψ v : V → ℝ) ∈ S := hEE.subset (Or.inr (mem_image_of_mem _ hve'))
    have hv2 : v.1.2 = 0 := (hψS v).1 hvS
    by_cases hv1 : v.1.1 = 0
    · refine hvC (hDS.subset ⟨?_, (hmem _).1 hvS⟩)
      have h := (hψD v).2 ⟨hv1, hv2.ge⟩
      exact Subtype.val_injective.mem_set_image.1 (hDR.superset h)
    obtain ⟨u, hu, hua, w, hw, hvw⟩ := hψw v hv2 hv1
    have hwE : (ψ v : V → ℝ) ∈ E := by
      rw [hvw]
      rcases hua.lt_or_gt with h | h
      · exact hPE ⟨(u, w), ⟨⟨hu.1, h⟩, hw⟩, rfl⟩
      · refine (hseg hs hu.1 hu.2.le (curveAt_subset _ _ _ hw) (fun u' hu' => ?_) fun _ _ => h).1
          (hτE w (curveAt_subset _ _ _ hw).1)
        exact (hP.mem_iff s hs u' ⟨hu.1.trans_le hu'.1, hu'.2⟩ w (curveAt_subset _ _ _ hw).2).2
          (Or.inl ⟨(curveAt_subset _ _ _ hw).1, by rwa [← curveAt_eq_of_mem_curveAt hw]⟩)
    exact hvC (Subtype.val_injective.mem_set_image.1
      (hDC.symm ▸ hEint.subset ⟨hwE, mem_image_of_mem _ hve'⟩))
  constructor
  · rintro (⟨w, hw, he⟩ | hE)
    · obtain ⟨h, -, -⟩ | ⟨rfl, rfl, rfl⟩ := radial_eq_radial (hT.card_eq s hs)
        (hT.card_eq s' hs') hw.1 hz ⟨h0, h1.le⟩ ht0 he
      · exact absurd h h1.ne
      · exact Or.inr ⟨x, hx, mem_insert _ _, (radial_mem_piece_iff hT hd hs hx ht0 hw.1).2
          (Or.inr ⟨hw, rfl⟩)⟩
    · rcases (hP.mem_iff s' hs' t ht z hz).1 (hES hE) with ⟨hzτ, hzQ⟩ | ⟨y, hy, hyQ, hp⟩
      · by_cases hsame : (s', curveAt τ s' z) = (s, curveAt τ s x)
        · obtain ⟨rfl, hcz⟩ := Prod.mk.inj hsame
          have hzc : z ∈ curveAt τ s' x := hcz ▸ mem_curveAt ⟨hzτ, hz⟩
          refine Or.inr ⟨x, hx, mem_insert _ _, (radial_mem_piece_iff hT hd hs hx ht0 hz).2
            (Or.inl ⟨hzc, not_lt.1 fun h => hin ⟨ht.1, h⟩ hzc hE⟩)⟩
        · exact Or.inl ⟨hzτ, fun h => (mem_insert_iff.1 h).elim hsame hzQ⟩
      · exact Or.inr ⟨y, hy, mem_insert_of_mem _ hyQ, hp⟩
  · rintro (⟨hzτ, hzQ⟩ | ⟨y, hy, hyQ, hp⟩)
    · rw [mem_insert_iff, not_or] at hzQ
      refine Or.inr ((hseg hs' ht.1 ht.2 ⟨hzτ, hz⟩ (fun u hu => ?_) ?_).1 (hτE z hzτ))
      · exact (hP.mem_iff s' hs' u ⟨ht.1.trans_le hu.1, hu.2⟩ z hz).2 (Or.inl ⟨hzτ, hzQ.2⟩)
      · rintro rfl hzc
        exact absurd (congrArg (Prod.mk s') (curveAt_eq_of_mem_curveAt hzc).symm) hzQ.1
    · rcases mem_insert_iff.1 hyQ with hye | hyQ
      · obtain ⟨rfl, hyc⟩ := Prod.mk.inj hye
        have hp' := (radial_mem_piece_iff hT hd hs hy ht0 hz).1 hp
        rw [hyc] at hp'
        rcases hp' with ⟨hzc, hat⟩ | ⟨hzR, rfl⟩
        · rcases hat.eq_or_lt with hat | hat
          · exact Or.inl ⟨z, curveAt_subset_region _ _ _ _ hzc, by rw [← hat]⟩
          · refine Or.inr ((hseg hs' ht.1 ht.2 (curveAt_subset _ _ _ hzc) (fun u hu => ?_)
              fun _ _ => hat).1 (hτE z (curveAt_subset _ _ _ hzc).1))
            exact (hP.mem_iff s' hs' u ⟨ht.1.trans_le hu.1, hu.2⟩ z hz).2
              (Or.inl ⟨(curveAt_subset _ _ _ hzc).1, by rwa [← curveAt_eq_of_mem_curveAt hzc]⟩)
        · exact Or.inl ⟨z, hzR, rfl⟩
      · refine Or.inr ((side _ (hτ.isPreconnected_piece_fill hT hd hs' hy)
          (hP.piece_subset hd hs' hy hyQ) ?_ y (mem_piece hd hs' hy) hy.1).1 (hτE y hy.1) hp)
        refine disjoint_left.2 fun p hp hpC => ?_
        obtain ⟨w, hw, rfl⟩ := hpC
        have hwR := curveAt_subset_region τ s x (q s) hw
        rcases hτ.eq_or_mem_of_mem_piece hT hd hs hs' hx hy
          (Or.inr (mem_image_of_mem _ hwR)) hp with ⟨rfl, he⟩ | ⟨h, -⟩
        · exact hxQ (he ▸ hyQ)
        · exact hτC _ (curveAt_subset _ _ _ h).1 (mem_image_of_mem _ hw)

end IsPartlyFilled

end EquivariantSphere
