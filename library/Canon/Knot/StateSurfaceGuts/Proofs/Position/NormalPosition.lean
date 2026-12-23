/-
Families of bands are moved to normal position against a prime disc system.
-/
import Canon.Bridge.Proofs.Guts.Straight.OfRim
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBandWords
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalCircles
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalFibred
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalMinimal
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalReparam
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSameEdge
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSpans
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSquareEdge

/-!
# Normal position of bands

A family of bands whose squares run across the parabolic annuli is first moved to meet the rims
least often, then straightened against the discs without change on the boundary, and freed of
circles.  Then every meeting runs across its band between two different edges and no side turns
back, so the bands are normal in suitable parameters.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_isNormal`: the normal position of bands.
-/

open Set Topology Metric
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type} [TopologicalSpace X] [T2Space X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- Having no direct crossing back depends on the part in the boundary alone. -/
theorem DiscSystem.HasNoBacktrack.congr {T T' : Set X} (h : D.HasNoBacktrack T)
    (hP : P ⊆ TopManifold.boundary 3 X)
    (he : T' ∩ TopManifold.boundary 3 X = T ∩ TopManifold.boundary 3 X) : D.HasNoBacktrack T' := by
  intro γ J hγ
  have hiff : ∀ x ∈ P, (x ∈ T' ↔ x ∈ T) := fun x hx =>
    ⟨fun h' => (he.subset ⟨h', hP hx⟩).1, fun h' => (he.superset ⟨h', hP hx⟩).1⟩
  refine h γ J ⟨hγ.isOpen, hγ.ordConnected, hγ.continuousOn,
    fun s hs => ⟨(hiff _ (hγ.mapsTo hs).2.1).1 (hγ.mapsTo hs).1, (hγ.mapsTo hs).2⟩, hγ.period,
    fun U hU hUo => he ▸ hγ.exists_isOpen U hU hUo, fun c hc hcT => hγ.exists_lift c hc
      fun u hu => ⟨(hiff _ (hcT hu).2.1).2 (hcT hu).1, (hcT hu).2⟩⟩

omit [T2Space X] in
/-- The meetings lie on the middle discs. -/
private theorem slab_mem_middle (i : Fin m) (z : closedBall (0 : ℂ) 1) :
    D.slab i (z, 0) ∈ D.middle :=
  mem_iUnion.2 ⟨i, _, rfl, rfl⟩

omit [T2Space X] in
/-- Two rim points of an arc of a middle disc are its ends. -/
private theorem eq_ends {i i' : Fin m} {α : C(I, closedBall (0 : ℂ) 1)}
    (hend : ∀ s, ‖(α s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1) {z : closedBall (0 : ℂ) 1} (hz : ‖(z : ℂ)‖ = 1)
    (hmem : D.slab i (z, 0) ∈ range fun s => D.slab i' (α s, 0)) :
    i = i' ∧ (z = α 0 ∨ z = α 1) := by
  obtain ⟨s, hs⟩ := hmem
  obtain rfl : i = i' := by_contra fun hne =>
    disjoint_left.1 (D.disjoint_range hne) ⟨_, rfl⟩ ⟨_, hs⟩
  obtain rfl : α s = z := (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective hs)).1
  exact ⟨rfl, ((hend s).1 hz).imp (congrArg α) (congrArg α)⟩

/-- An arc in a preimage lies in one component of it. -/
private theorem exists_snd_eq {Y : Type*} [TopologicalSpace Y] {S : Set (Y × I)}
    (v : C(I, Y × I)) (hv : ∀ s, v s ∈ S) {p : Y × I} (hp : p ∈ range v)
    (h : (v 0).2 = 0 ∧ (v 1).2 = 1 ∨ (v 0).2 = 1 ∧ (v 1).2 = 0) (e : I) (he : e = 0 ∨ e = 1) :
    ∃ p' ∈ connectedComponentIn S p, p'.2 = e := by
  have hsub := (isPreconnected_range v.continuous).subset_connectedComponentIn hp
    (range_subset_iff.2 hv)
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases he with rfl | rfl
  exacts [⟨_, hsub ⟨0, rfl⟩, h0⟩, ⟨_, hsub ⟨1, rfl⟩, h1⟩, ⟨_, hsub ⟨1, rfl⟩, h1⟩,
    ⟨_, hsub ⟨0, rfl⟩, h0⟩]

variable {k l : ℕ} {a : Fin k → C(Circle × I, X)} {q : Fin l → C(I × I, X)}

/-- Straight bands without circles and without crossing back are normal in suitable parameters. -/
private theorem exists_normal_of_noBacktrack (hX : IsPared P)
    (hP : Manifold3.IsIncompressiblePair P) (hD : D.IsPrime) (H : IsBandFamily P a q)
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1)))
    (hS : D.IsStraight (bandUnion a q))
    (hcirc : D.arcPart (bandUnion a q) = bandUnion a q ∩ D.middle)
    (hd : Disjoint (bandUnion a q ∩ D.middle) (parabolic P))
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ bandUnion a q ↔ D.slab i (z, 0) ∈ bandUnion a q))
    (hback : D.HasNoBacktrack (bandUnion a q)) :
    ∃ (a' : Fin k → C(Circle × I, X)) (q' : Fin l → C(I × I, X)), IsBandFamily P a' q' ∧
      (∀ i, range (a' i) = range (a i) ∧ IsNormalAnnulus D (a' i)) ∧
      ∀ j, range (q' j) = range (q j) ∧ IsNormalSquare D (q' j) := by
  have hk : ∀ i, D.sides i ≠ 0 := fun i => by have := hD.two_le_sides i; omega
  have hvert : ∀ j (p : I × I), (p.1 = 0 ∨ p.1 = 1) → q j p ∉ D.middle := fun j p hp hm =>
    disjoint_left.1 hd ⟨Or.inr (mem_iUnion.2 ⟨j, p, rfl⟩), hm⟩ (H.vertical_mem_parabolic j hp)
  have hspanA : ∀ i (p : Circle × I), a i p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn ((a i) ⁻¹' D.middle) p, p'.2 = e := fun i p hp e he => by
    obtain ⟨i', α, v, -, hv, hpv, hends, -⟩ :=
      IsBandFamily.exists_spans_annulus hk hS hwid hback hcirc H i hp
    exact exists_snd_eq v (fun s => show a i (v s) ∈ D.middle from hv s ▸ slab_mem_middle _ _)
      hpv hends e he
  have hspanQ : ∀ j (p : I × I), q j p ∈ D.middle → ∀ e : I, (e = 0 ∨ e = 1) →
      ∃ p' ∈ connectedComponentIn ((q j) ⁻¹' D.middle) p, p'.2 = e := fun j p hp e he => by
    obtain ⟨i', α, v, -, hv, hpv, hends, -⟩ :=
      IsBandFamily.exists_spans_square hk hS hwid hback hcirc H j (hvert j) hp
    exact exists_snd_eq v (fun s => show q j (v s) ∈ D.middle from hv s ▸ slab_mem_middle _ _)
      hpv hends e he
  have hwordA := fun i => IsBandFamily.length_word_annulus hk hwid hback H i
  refine exists_normal_reparam D H hS hvert hspanA hspanQ (fun i z z' hz hz' hne hmem => ?_)
    hwordA fun j => IsBandFamily.length_word_square hk hwid hback H j (hvert j)
  have hx := connectedComponentIn_nonempty_iff.1 ⟨_, hmem⟩
  have hself := mem_connectedComponentIn hx
  rcases hx.1 with hxa | hxq
  · obtain ⟨o, p, hp⟩ := mem_iUnion.1 hxa
    obtain ⟨i', α, v, hend, hv, -, -, hcomp⟩ :=
      IsBandFamily.exists_spans_annulus hk hS hwid hback hcirc H o (p := p) (hp ▸ hx.2)
    rw [hp] at hcomp
    have hsub := (isPreconnected_range ((D.isOpenEmbedding_slab i').continuous.comp
      (α.continuous.prodMk continuous_const))).subset_connectedComponentIn
        (F := range (a o) ∩ D.middle) (hcomp hself)
        (range_subset_iff.2 fun s => ⟨⟨v s, hv s⟩, slab_mem_middle _ _⟩)
    exact H.annulus_edges_ne hX hP D hD hS hspanA hwordA o i z z' hz hz' hne (hsub (hcomp hmem))
  · obtain ⟨o, p, hp⟩ := mem_iUnion.1 hxq
    obtain ⟨i', α, v, hend, hv, -, hends, hcomp⟩ :=
      IsBandFamily.exists_spans_square hk hS hwid hback hcirc H o (hvert o) (p := p) (hp ▸ hx.2)
    rw [hp] at hcomp
    obtain ⟨rfl, h⟩ := eq_ends hend hz (hcomp hself)
    obtain ⟨-, h'⟩ := eq_ends hend hz' (hcomp hmem)
    have key := IsBandFamily.square_edges_ne hX H o (hqA o 0 (Or.inl rfl)) (hk i) α v hv hends
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl
    · exact absurd rfl hne
    · exact key
    · intro h
      refine key ?_
      rw [← connectedComponentIn_eq h]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h⟩)
    · exact absurd rfl hne

omit [T2Space X] in
/-- The image under a composite. -/
private theorem image_trans (e f : X ≃ₜ X) (S : Set X) : e.trans f '' S = f '' (e '' S) := by
  rw [image_image]
  rfl

/-- **Normal position of bands.**  A family of bands whose vertical sides run across the annuli
is carried by an isotopy which keeps `P` to bands normal against a prime system. -/
theorem exists_keepsSet_isNormal (hX : IsPared P) (hP : Manifold3.IsIncompressiblePair P)
    (D : DiscSystem P m) (hD : D.IsPrime) (H : IsBandFamily P a q)
    (hqA : ∀ j, ∀ e : I, e = 0 ∨ e = 1 →
      ¬ JoinedIn (P ∩ parabolic P) (q j (e, 0)) (q j (e, 1))) :
    ∃ (h : I → X ≃ₜ X) (a' : Fin k → C(Circle × I, X)) (q' : Fin l → C(I × I, X)),
      KeepsSet P h ∧ IsBandFamily P a' q' ∧
      (∀ i, range (a' i) = h 1 '' range (a i) ∧ IsNormalAnnulus D (a' i)) ∧
      ∀ j, range (q' j) = h 1 '' range (q j) ∧ IsNormalSquare D (q' j) := by
  obtain ⟨h₁, hh₁, hR, hd, hwid, hback⟩ := H.exists_minimal_position hX hD hqA
  rw [image_bandUnion] at hR
  obtain ⟨h₂, hh₂, hfix₂, -, hS₂⟩ :=
    (H.map hh₁ 1).exists_keepsSet_isStraight_of_rim hX D hR one_pos
  rw [← image_bandUnion, ← image_trans, image_bandUnion] at hS₂
  obtain ⟨h₃, hh₃, hfix₃, hS₃, hcirc⟩ :=
    (H.map (hh₁.trans hh₂) 1).exists_circles_removed hX D hS₂
  rw [← image_bandUnion, ← image_trans] at hS₃ hcirc
  set T := h₁ 1 '' bandUnion a q
  set h : I → X ≃ₜ X := fun t => ((h₁ t).trans (h₂ t)).trans (h₃ t) with hh
  set T' := h 1 '' bandUnion a q with hT'
  have hfix : ∀ x ∈ TopManifold.boundary 3 X, (x ∈ T' ↔ x ∈ T) := fun x hx => by
    have e : T' = h₃ 1 '' (h₂ 1 '' T) := by
      rw [hT', hh, image_trans, image_trans]
    conv_lhs => rw [e, ← hfix₃ 1 x hx, (h₃ 1).injective.mem_set_image, ← hfix₂ 1 x hx,
      (h₂ 1).injective.mem_set_image]
  have hmid : D.middle ∩ parabolic P ⊆ TopManifold.boundary 3 X := fun x hx =>
    closure_minimal sdiff_subset (TopManifold.isClosed_boundary_of_forall_exists_chart fun y =>
      hX.isManifold.exists_halfSpace_chart y) hx.2
  have hd' : Disjoint (T' ∩ D.middle) (parabolic P) := disjoint_left.2 fun x hx hp =>
    disjoint_left.1 hd ⟨(hfix x (hmid ⟨hx.2, hp⟩)).1 hx.1, hx.2⟩ hp
  have hwid' : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T' ↔ D.slab i (z, 0) ∈ T') := fun i z t hz ht => by
    rw [hfix _ ((D.slab_mem_boundary_iff i _).2 hz), hfix _ ((D.slab_mem_boundary_iff i _).2 hz)]
    exact hwid i z t hz ht
  have hback' : D.HasNoBacktrack T' := hback.congr hX.subset_boundary <| by
    ext x
    exact ⟨fun hx => ⟨(hfix x hx.2).1 hx.1, hx.2⟩, fun hx => ⟨(hfix x hx.2).2 hx.1, hx.2⟩⟩
  have hkeep : KeepsSet P h := (hh₁.trans hh₂).trans hh₃
  rw [hT', image_bandUnion] at hd' hwid' hback' hS₃ hcirc
  have himg : h 1 '' (P ∩ parabolic P) = P ∩ parabolic P := by
    rw [image_inter (h 1).injective, hkeep.2.2 1, image_parabolic_homeomorph _ (hkeep.2.2 1)]
  have hmem : ∀ x, h 1 x ∈ P ∩ parabolic P ↔ x ∈ P ∩ parabolic P := fun x => by
    conv_lhs => rw [← himg, (h 1).injective.mem_set_image]
  obtain ⟨a', q', H', ha', hq'⟩ := exists_normal_of_noBacktrack hX hP hD (H.map hkeep 1)
    (fun j e he hJ => hqA j e he (by
      obtain ⟨γ, hγ⟩ := hJ
      refine ⟨(γ.map (h 1).symm.continuous).cast ((h 1).symm_apply_apply _).symm
        ((h 1).symm_apply_apply _).symm, fun t => ?_⟩
      rw [← hmem]
      simpa using hγ t))
    hS₃ hcirc hd' hwid' hback'
  exact ⟨h, a', q', hkeep, H',
    fun i => ⟨(ha' i).1.trans (range_comp (h 1) (a i)), (ha' i).2⟩,
    fun j => ⟨(hq' j).1.trans (range_comp (h 1) (q j)), (hq' j).2⟩⟩

end SkeinStructure.Guts

end
