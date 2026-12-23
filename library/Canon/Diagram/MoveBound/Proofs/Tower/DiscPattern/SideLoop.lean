/-
A loop beside a surface into which discs do not retreat.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutManifold
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideBand
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CompressibleDisc
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutInjective
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatBandFamily
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatSetCompact
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut

/-!
# A loop beside a surface

When a band family's surface is not injective on fundamental groups, van Kampen's theorem for the
open band and the complement of the surface gives a loop in the surface, not null there, whose
copy at one end of the bands is null in what the open bands leave; it can be pushed off the
boundary of the manifold.  For flat numbers with two sides this is a loop in one open side.

## Main results

* `LowDimensionalTopology.Tower.card_face_eq_and_card_tetrahedra_eq_one`
* `LowDimensionalTopology.Tower.mem_boundary_of_card_eq_one`
* `LowDimensionalTopology.Tower.IsBandFamily.exists_level_loop`
* `LowDimensionalTopology.Tower.exists_side_loop`
-/

open Set Function Topology Canon Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Knottedness NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Canon.Chartwise
open NormalSurfaces.Knottedness.PatternedComplex
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {N K : ℕ} {Y : Set (Fin N → ℝ)} {S : Set Y} {c : S × ℝ → Y}

/-- **A loop at one end of the bands.**  When the surface is not injective on fundamental groups,
a loop in it off the boundary and not null in it has a null copy at one end of the bands. -/
theorem IsBandFamily.exists_level_loop (hman : TopManifold.IsTopologicalManifold 3 Y)
    (hb : IsBandFamily K S c) {x : S}
    (hx : ¬ Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, Y)) x)) :
    ∃ (ε : ℝ) (γ : C(Circle, S)) (γ' : C(Circle, ↥(c '' {p | |p.2| < 1})ᶜ)),
      |ε| = 1 ∧ (∀ z, (γ z : Y) ∉ manifoldBoundary 3 Y) ∧ ¬ γ.Nullhomotopic ∧
        γ'.Nullhomotopic ∧ ∀ z, (γ' z : Y) = c (γ z, ε) := by
  classical
  have hc := hb.isOpenEmbedding
  let e := hc.isEmbedding.toHomeomorph
  let co : C(↥(range c), S × ℝ) := ⟨e.symm, e.symm.continuous⟩
  have hco : ∀ z, c (co z) = z := fun z => congrArg Subtype.val (e.apply_symm_apply z)
  have hlevel : ∀ {ε : ℝ}, |ε| = 1 → ∀ s : S, c (s, ε) ∈ (c '' {p | |p.2| < 1})ᶜ :=
    fun hε s ⟨q, hq, he⟩ => by
      obtain rfl := hc.injective he
      exact absurd hε (ne_of_lt hq)
  have hzero : ∀ p, c p ∈ S → p.2 = 0 := fun p hp =>
    (congrArg Prod.snd (hc.injective (hb.apply_zero ⟨c p, hp⟩))).symm
  by_contra hno
  -- a null copy at an end makes the loop null
  have H : ∀ (ε : ℝ) (γ : C(Circle, S)) (γ' : C(Circle, ↥(c '' {p | |p.2| < 1})ᶜ)), |ε| = 1 →
      γ'.Nullhomotopic → (∀ z, (γ' z : Y) = c (γ z, ε)) → γ.Nullhomotopic := by
    intro ε γ γ' hε hnull he
    by_contra hγ
    obtain ⟨F, hF0, hFV, -, hF1⟩ := hman.toOther.exists_push_into_interior hc.isOpen_range
      hb.isCompact fun y hy => ⟨(⟨y, hy⟩, 0), hb.apply_zero ⟨y, hy⟩⟩
    let push : C(I × Circle, S) :=
      ⟨fun q => (co ⟨F (q.1, γ q.2), hFV _ _ ⟨(γ q.2, 0), hb.apply_zero _⟩⟩).1, by fun_prop⟩
    have hpush0 : ∀ z, push (0, z) = γ z := fun z => by
      refine congrArg Prod.fst (hc.injective ((hco _).trans ?_) :
        co ⟨F (0, γ z), _⟩ = (γ z, (0 : ℝ)))
      rw [hb.apply_zero]
      exact hF0 _
    let γ₁ : C(Circle, S) := ⟨fun z => push (1, z), by fun_prop⟩
    let γ₁' : C(Circle, ↥(c '' {p | |p.2| < 1})ᶜ) :=
      ⟨fun z => ⟨c (γ₁ z, ε), hlevel hε _⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
    have hom : γ.Homotopic γ₁ := ⟨⟨push, hpush0, fun z => rfl⟩⟩
    have hom' : γ'.Homotopic γ₁' := ⟨⟨⟨fun q => ⟨c (push q, ε), hlevel hε _⟩,
      (hc.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun z => Subtype.ext (by simp [hpush0, he]), fun z => rfl⟩⟩
    refine hno ⟨ε, γ₁, γ₁', hε, fun z hz => ?_, fun hn => hγ ?_, ?_, fun z => rfl⟩
    · set q : ↥(range c) := ⟨F (1, γ z), hFV _ _ ⟨(γ z, 0), hb.apply_zero _⟩⟩ with hq
      have := hb.apply_mem_manifoldBoundary (x := (co q).1) hz (co q).2
      rw [Prod.mk.eta, hco q] at this
      exact this (hF1 _ (γ z).2)
    · obtain ⟨y, hy⟩ := hn
      exact ⟨y, hom.trans hy⟩
    · obtain ⟨y, hy⟩ := hnull
      exact ⟨y, hom'.symm.trans hy⟩
  -- the loops beside the surface
  let A : Set Y := range c
  have hsplit : ∀ γ : C(Circle, ↥(A ∩ Sᶜ)), ∃ ε : ℝ, |ε| = 1 ∧
      ∃ L : C(S, ↥(A ∩ Sᶜ)), (∀ s, (L s : Y) = c (s, ε)) ∧
        γ.Homotopic (L.comp ⟨fun z => (co ⟨γ z, (γ z).2.1⟩).1, by fun_prop⟩) := by
    intro γ
    let g : C(Circle, S × ℝ) := ⟨fun z => co ⟨γ z, (γ z).2.1⟩, by fun_prop⟩
    have hne : ∀ z, (g z).2 ≠ 0 := fun z hz => (γ z).2.2 <| by
      rw [← hco ⟨γ z, (γ z).2.1⟩, show co ⟨γ z, (γ z).2.1⟩ = ((g z).1, 0) from Prod.ext rfl hz,
        hb.apply_zero]
      exact (g z).1.2
    obtain ⟨ε, hε, hpos⟩ : ∃ ε : ℝ, |ε| = 1 ∧ ∀ z, 0 < ε * (g z).2 := by
      have hcon : Continuous fun z => (g z).2 := by fun_prop
      have hiv : ∀ a b, (g a).2 < 0 → 0 < (g b).2 → False := fun a b ha hb' => by
        obtain ⟨z, hz⟩ := intermediate_value_univ a b hcon ⟨ha.le, hb'.le⟩
        exact hne z hz
      rcases (hne 1).lt_or_gt with h1 | h1
      · refine ⟨-1, by norm_num, fun z => ?_⟩
        rcases (hne z).lt_or_gt with h | h
        · linarith
        · exact (hiv 1 z h1 h).elim
      · refine ⟨1, by norm_num, fun z => ?_⟩
        rcases (hne z).lt_or_gt with h | h
        · exact (hiv z 1 h h1).elim
        · linarith
    have hmem : ∀ (u : I) z, c ((g z).1, (1 - (u : ℝ)) * (g z).2 + u * ε) ∈ A ∩ Sᶜ := fun u z =>
      ⟨mem_range_self _, fun h => by
        have h0 : (1 - (u : ℝ)) * (ε * (g z).2) + u * (ε * ε) = 0 := by
          linear_combination ε * hzero _ h
        rw [show ε * ε = 1 by rw [← abs_mul_abs_self, hε, one_mul]] at h0
        rcases eq_or_lt_of_le u.2.1 with hu | hu
        · rw [← hu] at h0; linarith [hpos z]
        · nlinarith [hpos z, u.2.2]⟩
    have hL : ∀ s : S, c (s, ε) ∈ A ∩ Sᶜ := fun s => ⟨mem_range_self _, fun h => by
      have h' : ε = 0 := hzero _ h
      rw [h', abs_zero] at hε
      exact zero_ne_one hε⟩
    refine ⟨ε, hε, ⟨fun s => ⟨_, hL s⟩, (hc.continuous.comp (by fun_prop)).subtype_mk _⟩,
      fun s => rfl, ⟨⟨⟨fun q => ⟨_, hmem q.1 q.2⟩,
        (hc.continuous.comp (by fun_prop)).subtype_mk _⟩, fun z => Subtype.ext ?_,
        fun z => Subtype.ext ?_⟩⟩⟩
    · simp [g, hco]
    · simp [g]
  obtain ⟨r, hr⟩ :=
    Chambers.exists_pushCompl ⟨S, c, hb.isCompact, hb.isOpenEmbedding, hb.apply_zero⟩
  have hW : (c '' {p | |p.2| < 1})ᶜ = NormalSurfaces.TorusUniqueness.cutSet c := by
    simp [NormalSurfaces.TorusUniqueness.cutSet, abs_lt]
  -- so the open band is injective
  have hband : ∀ a : A, Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, Y)) a) := by
    refine fundamentalGroup_map_injective_of_union hc.isOpen_range
      hb.isCompact.isClosed.isOpen_compl
      (eq_univ_of_forall fun y => ?_)
      (fun y O hO => hman.toOther.exists_simplyConnected_nhds_of_isOpenEmbedding .id y O hO)
      (fun a => by_contra fun h => ?_) (fun a => by_contra fun h => ?_)
    · by_cases hy : y ∈ S
      · exact .inl ⟨_, hb.apply_zero ⟨y, hy⟩⟩
      · exact .inr hy
    · obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ h
      obtain ⟨ε, -, L, -, hhom⟩ := hsplit γ
      obtain ⟨y, hy⟩ := (hnull.comp_right (ContinuousMap.fst.comp co)).comp_right L
      exact hγ ⟨y, hhom.trans hy⟩
    · obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ h
      obtain ⟨ε, hε, L, hL, hhom⟩ := hsplit γ
      set γ₀ : C(Circle, S) := ⟨fun z => (co ⟨γ z, (γ z).2.1⟩).1, by fun_prop⟩
      let j : C(↥(A ∩ Sᶜ), ↥Sᶜ) := ⟨inclusion inter_subset_right, continuous_inclusion _⟩
      let p : C(↥Sᶜ, ↥(c '' {p | |p.2| < 1})ᶜ) :=
        ⟨fun y => ⟨(r y).1, hW.ge (r y).2⟩, by fun_prop⟩
      have hW' : (j.comp (L.comp γ₀)).Nullhomotopic := by
        obtain ⟨y, hy⟩ := hnull
        exact ⟨y, ((ContinuousMap.Homotopic.refl j).comp hhom).symm.trans hy⟩
      have hlift : ∀ z, (p.comp (j.comp (L.comp γ₀)) z : Y) = c (γ₀ z, ε) := fun z => by
        have hmem : ((L (γ₀ z)) : Y) ∈ NormalSurfaces.TorusUniqueness.cutSet c := by
          rw [hL, ← hW]; exact hlevel hε _
        exact (congrArg Subtype.val (hr _ hmem)).trans (hL _)
      obtain ⟨y, hy⟩ := (H ε γ₀ _ hε (hW'.comp_right p) hlift).comp_right L
      exact hγ ⟨y, hhom.trans hy⟩
  -- and with it the surface
  obtain ⟨γ, -, hγ, hnull⟩ := exists_circleMap_of_not_injective _ hx
  let i : C(S, A) := ⟨fun s => ⟨c (s, 0), mem_range_self _⟩,
    (hc.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hi : (i.comp γ).Nullhomotopic := nullhomotopic_of_injective _ _ (hband _) (by
    convert hnull using 1
    exact ContinuousMap.ext fun z => hb.apply_zero _)
  refine hγ ?_
  convert hi.comp_right (ContinuousMap.fst.comp co) using 1
  exact ContinuousMap.ext fun z => (congrArg Prod.fst
    (hc.injective (hco ⟨c (γ z, 0), mem_range_self _⟩) :
      co ⟨c (γ z, 0), _⟩ = (γ z, (0 : ℝ)))).symm

/-- A face without a partner is a triangle of one tetrahedron only. -/
theorem card_face_eq_and_card_tetrahedra_eq_one {τ : Type*} [DecidableEq τ] {n : ℕ}
    {v v₀ : Fin n → Fin 4 → τ} (hinj : ∀ u, Injective (v u))
    (hrange : ∀ u, range (v u) = range (v₀ u)) {t : Fin n} {a : Fin 4}
    (hun : ∀ q, ¬ Stage.Matched v (t, a) q) :
    (Stage.faceSet v (t, a)).card = 3 ∧
      (Finset.univ.filter fun u => Stage.faceSet v (t, a) ⊆ Finset.univ.image (v₀ u)).card = 1 := by
  have himage : ∀ u, Finset.univ.image (v₀ u) = Finset.univ.image (v u) := fun u =>
    Finset.coe_injective (by simpa using (hrange u).symm)
  have hface : ∀ u b, (Stage.faceSet v (u, b)).card = 3 := fun u b => by
    rw [Stage.faceSet, Finset.card_image_of_injective _ (hinj u),
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
  refine ⟨hface t a, Finset.card_eq_one.2 ⟨t, Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ t,
      (himage t).symm ▸ Finset.image_subset_image (Finset.erase_subset _ _)⟩, fun u hu => ?_⟩⟩⟩
  have hsub := (himage u) ▸ (Finset.mem_filter.1 hu).2
  by_contra hut
  obtain ⟨b, hb⟩ : ∃ b, v u b ∉ Stage.faceSet v (t, a) := by
    by_contra! hall
    have h4 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4))) (v u)
      (fun b _ => hall b) (hinj u).injOn
    simp [hface t a] at h4
  refine hun (u, b) ⟨hut, (Finset.eq_of_subset_of_card_le (fun k hk => ?_)
    ((hface u b).trans (hface t a).symm).le).symm⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 (hsub hk)
  exact Finset.mem_image.2
    ⟨c, Finset.mem_erase.2 ⟨fun h' : c = b => hb (h' ▸ hk), Finset.mem_univ c⟩, rfl⟩

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}

/-- A point with weights on a triangle of one tetrahedron only is in the boundary. -/
theorem mem_boundary_of_card_eq_one (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {w : Finset (Fin (d.1 + 1))} (hw : w.card = 3)
    (hone : (Finset.univ.filter fun t => w ⊆ Finset.univ.image (V t)).card = 1)
    {p : tetrahedraSpace d} (hp : ∀ i, (p : Fin (d.1 + 1) → ℝ) i ≠ 0 → i ∈ w) :
    p ∈ TopManifold.boundary 3 (tetrahedraSpace d) := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  have hstd : (p : Fin (d.1 + 1) → ℝ) ∈ stdSimplex ℝ (Fin (d.1 + 1)) := by
    obtain ⟨l, -, hz⟩ := mem_iUnion₂.1 p.2
    exact hz.1
  rw [← Subtype.val_injective.mem_set_image (a := p), image_boundary_eq_sideSpace hman,
    space_spanComplex, mem_iUnion₂]
  exact ⟨w, Finset.mem_coe.2 (TriangleSurface.mem_boundaryTriangles.2
    ⟨hw, (card_tetrahedra_eq_degree hd hV hinj hne w).symm.trans hone⟩), hstd,
    fun i hi => by_contra fun h => hi (hp i h)⟩

/-- **A loop in one open side.**  When discs do not retreat into the flat discs of two-sided
numbers in a list in space, some loop of an open side is null in the cut space and not null in
the closed side. -/
theorem exists_side_loop (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hV : ∀ t, ∃ p : Equiv.Perm (Fin 4), ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) t (p a))
    {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    (hx : CarriesPattern x Q) {s : Point Q.count → Bool} (hs : Q.IsCoorientation s)
    (hnot : ¬ DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) :
    ∃ (b : Bool) (hsub : sideRegion (P := Q) x s b ⊆ closedSide (P := Q) x s b)
      (hcut : sideRegion (P := Q) x s b ⊆ cutComplement V x)
      (γ : C(Circle, sideRegion (P := Q) x s b)),
      ¬ ((⟨inclusion hsub, continuous_inclusion _⟩ :
        C(sideRegion (P := Q) x s b, closedSide (P := Q) x s b)).comp γ).Nullhomotopic ∧
      ((⟨inclusion hcut, continuous_inclusion _⟩ :
        C(sideRegion (P := Q) x s b, cutComplement V x)).comp γ).Nullhomotopic := by
  classical
  have hperm := hV
  choose ρ' hρ' using hV
  obtain ⟨V₀, hV₀, -, -, -, hspace₀⟩ := exists_memberLabels hd
  have hσ : ∀ t a, V t a = V₀ t (ρ' t a) := fun t a => Fin.ext ((hρ' t a).trans (hV₀ t _))
  let ρ : Fin (tetraList d).length → Equiv.Perm (Fin 4) := fun t => (ρ' t).symm
  have hρ : ∀ t a, V₀ t a = V t (ρ t a) := fun t a => by simp [hσ, ρ]
  have hrange' : ∀ t, range (V t) = range (V₀ t) := fun t => by
    rw [show V t = V₀ t ∘ ρ' t from funext (hσ t), (ρ' t).surjective.range_comp]
  have hlink : IsEdgeLinked V := (isEdgeLinked_of_manifold hd hV₀ hman).perm hσ
  obtain ⟨ν, hν⟩ := hx.exists_isEdgeSideChoice hlink hs
  obtain ⟨x₀, ν₀, hx₀, hν₀, -, -, hband, hcutEq, -⟩ := exists_relabelledSides (ρ := ρ) hx.1 hρ hν
  have hw : ∀ t, ∑ k : Fin 10, x₀ (t, k) ≤ ∑ t, ∑ k : Fin 10, x₀ (t, k) := fun t =>
    Finset.single_le_sum (f := fun t => ∑ k : Fin 10, x₀ (t, k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)
  obtain ⟨c, hb, hcutc, hends, hlevel⟩ := exists_bandFamily_flat_of_sides hd hman hV₀ hx₀ hw
    (isCompact_flatSet V₀ x₀) hν₀
  have hflat : Subtype.val '' flatSet V₀ x₀ = placedBand V x {0} := by
    rw [← hband {0} (by simp)]
    ext z
    simp only [placedBand, mem_iUnion, mem_image, flatSet, mem_ofPred_eq]
    constructor
    · rintro ⟨p, ⟨t, y, hy, hyp⟩, rfl⟩
      exact ⟨t, y, hy, hyp⟩
    · rintro ⟨t, y, hy, rfl⟩
      exact ⟨⟨_, (hspace₀ _).2 ⟨t, y, rfl⟩⟩, ⟨t, y, hy, rfl⟩, rfl⟩
  obtain ⟨z₀, hz₀⟩ : ∃ z : flatSet V₀ x₀, ¬ Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(flatSet V₀ x₀, tetrahedraSpace d)) z) := by
    by_contra! hinj
    exact hnot (discsRetreat_of_isPi1Injective hflat.symm hinj)
  obtain ⟨ε, γ, γ', hε, hoff, hγ, hnull, heq⟩ := hb.exists_level_loop hman hz₀
  let g : C(Circle, Fin (d.1 + 1) → ℝ) :=
    ⟨fun z => (c (γ z, ε) : Fin (d.1 + 1) → ℝ),
      continuous_subtype_val.comp (hb.isOpenEmbedding.continuous.comp (by fun_prop))⟩
  rw [hcutEq] at hcutc
  have hgK : ∀ z, g z ∈ cutComplement V x := fun z =>
    hcutc ▸ ⟨γ' z, (γ' z).2, congrArg Subtype.val (heq z)⟩
  have hgend : ∀ z, g z ∈ placedBand V x {r | |r| ≤ 1 / 4} := fun z => by
    have hm : g z ∈ placedBand V₀ x₀ {r | |r| = 1 / 4} := hends ▸ ⟨_, ⟨(γ z, ε), hε, rfl⟩, rfl⟩
    rw [hband _ fun r hr => by simpa using hr] at hm
    obtain ⟨t, y, ⟨k, j, hj, hr⟩, he⟩ := mem_iUnion.1 hm
    exact mem_iUnion.2 ⟨t, y, ⟨k, j, hj, le_of_eq hr⟩, he⟩
  -- one side holds the loop
  have hlabel := fun p q ha hb hi => h.side_eq_of_labels hlink hs (p := p) (q := q) ha hb hi
  have hdisj : ∀ b, Disjoint (closedSide (P := Q) x s b) (closedSide (P := Q) x s (!b)) := fun b =>
    disjoint_closedSide hx.1 hx.2.1 hx.2.2 hlabel hs (by cases b <;> decide)
  have hcl : ∀ b, IsClosed (closedSide (P := Q) x s b) := fun b =>
    (Set.toFinite _).isClosed_biUnion fun e _ => isCompact_facet.isClosed
  have hcov : ∀ b z, g z ∈ closedSide (P := Q) x s b ∪ closedSide (P := Q) x s (!b) := fun b z =>
    closedSide_union_eq hx s b ▸ ⟨hgK z, hgend z⟩
  obtain ⟨b, hside⟩ : ∃ b, ∀ z, g z ∈ closedSide (P := Q) x s b := by
    obtain ⟨b, hb₁⟩ : ∃ b, g 1 ∈ closedSide (P := Q) x s b :=
      (hcov true 1).elim (fun h' => ⟨_, h'⟩) fun h' => ⟨_, h'⟩
    refine ⟨b, fun z => by_contra fun hz => ?_⟩
    obtain ⟨y, -, h₁, h₂⟩ := isPreconnected_closed_iff.1
      (isPreconnected_range g.continuous) _ _ (hcl b) (hcl !b)
      (range_subset_iff.2 (hcov b)) ⟨_, mem_range_self 1, hb₁⟩
      ⟨_, mem_range_self z, (hcov b z).resolve_left hz⟩
    exact Set.disjoint_left.1 (hdisj b) h₁ h₂
  have hpl : IsPLManifoldSet 3 (cutComplement V x) := by
    have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
    obtain ⟨e, he⟩ := hemb
    exact hx.isPLManifoldSet hd (isOrientableManifold_of_isEmbedding hman he) hperm hlink hs
  have hgR : ∀ z, g z ∈ sideRegion (P := Q) x s b := fun z => by
    refine ⟨closedSide_subset_plBoundary hx.1 hx.2.1 hx.2.2 hpl b (hside z), fun hout => ?_⟩
    obtain ⟨e, ⟨hlake, hoffside⟩, hze⟩ := mem_iUnion₂.1 hout
    obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective e
    rw [Equiv.symm_apply_apply] at hoffside
    by_cases hu : ∀ p, u ≠ .beside p
    · obtain ⟨y, ⟨hy, hya⟩, hye⟩ := facet_cutPos_old hx.1 hx.2.1 hx.2.2 hu hze
      have hkind : Simplicial.kindOf V (dartEquiv h (Q.origin u)) = .lake := by
        rw [cut_kind] at hlake
        rcases u with e | p | p
        exacts [hlake, hlake, absurd rfl (hu p)]
      have hun : ∀ q, ¬ Stage.Matched V ((dartEquiv h (Q.origin u)).1,
          Simplicial.apex (dartEquiv h (Q.origin u)).2) q := fun q hq => by
        rw [(Simplicial.glueFun_of_matched h hq).1] at hkind
        cases hkind
      set t := (dartEquiv h (Q.origin u)).1
      set a := Simplicial.apex (dartEquiv h (Q.origin u)).2
      set w : Finset (Fin (d.1 + 1)) := Stage.faceSet V (t, a)
      obtain ⟨hw3, hone⟩ :=
        card_face_eq_and_card_tetrahedra_eq_one hx.1.label_injective hrange' hun
      have hbdy := mem_boundary_of_card_eq_one hd hV₀ hman (w := w) hw3 hone
        (p := c (γ z, ε)) fun i hi => by
          by_contra hiw
          refine hi ?_
          show g z i = 0
          rw [← hye]
          simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply,
            LinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hk : k = a
          · simp [hk, hya]
          · rw [if_neg fun e => hiw (Finset.mem_image.2
              ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, e.symm⟩), mul_zero]
      rw [hman.boundary_eq_other] at hbdy
      refine hoff z ?_
      let φ : flatSet V₀ x₀ × ℝ ≃ₜ flatSet V₀ x₀ × ℝ :=
        (Homeomorph.refl _).prodCongr (Homeomorph.addRight (-ε))
      rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hb.isOpenEmbedding,
        ← mem_manifoldBoundary_iff_of_isOpenEmbedding φ.isOpenEmbedding,
        ← mem_manifoldBoundary_iff_of_isOpenEmbedding hb.isOpenEmbedding] at hbdy
      simpa [φ, hb.apply_zero] using hbdy
    · push Not at hu
      obtain ⟨p, rfl⟩ := hu
      refine Set.disjoint_left.1 (hdisj b) (hside z) (mem_biUnion ?_ hze)
      simp only [mem_ofPred_eq, Equiv.symm_apply_apply, Pattern.OnSide] at hoffside ⊢
      revert hoffside
      cases s p <;> cases b <;> decide
  have hsub : sideRegion (P := Q) x s b ⊆ closedSide (P := Q) x s b :=
    sideRegion_subset_closedSide hx.1 hx.2.1 hx.2.2 hpl
  have hcut : sideRegion (P := Q) x s b ⊆ cutComplement V x := fun y hy => hy.1.1
  refine ⟨b, hsub, hcut, ⟨fun z => ⟨g z, hgR z⟩, by fun_prop⟩, fun hn => hγ ?_, ?_⟩
  · -- back along the bands
    have hmem : ∀ y : closedSide (P := Q) x s b,
        ∃ p : tetrahedraSpace d, (p : Fin (d.1 + 1) → ℝ) = y ∧ p ∈ range c := fun y => by
      obtain ⟨hyK, hyb⟩ : (y : Fin (d.1 + 1) → ℝ) ∈
          cutComplement V x ∩ placedBand V x {r | |r| ≤ 1 / 4} :=
        closedSide_union_eq hx s b ▸ Or.inl y.2
      rw [← hband _ fun r hr => by simpa using hr] at hyb
      obtain ⟨t, v, ⟨k, j, hj, hr⟩, he⟩ := mem_iUnion.1 hyb
      refine ⟨⟨_, (hspace₀ _).2 ⟨t, v, rfl⟩⟩, he, ?_⟩
      obtain ⟨q, -, hq⟩ := (hlevel (Icc (-(1 / 4)) (1 / 4)) subset_rfl t v
        ⟨_, (hspace₀ _).2 ⟨t, v, rfl⟩⟩ rfl).2 ⟨k, j, hj, abs_le.1 (le_trans (le_of_eq (by
          split_ifs <;> simp [abs_sub_comm])) hr)⟩
      exact ⟨q, hq⟩
    choose back hback hrange_back using hmem
    let e := hb.isOpenEmbedding.isEmbedding.toHomeomorph
    let proj : C(closedSide (P := Q) x s b, flatSet V₀ x₀) :=
      ⟨fun y => (e.symm ⟨back y, hrange_back y⟩).1, continuous_fst.comp
        (e.symm.continuous.comp (Continuous.subtype_mk (IsEmbedding.subtypeVal.continuous_iff.2
          (by simpa only [Function.comp_def, hback] using continuous_subtype_val)) _))⟩
    convert hn.comp_right proj using 1
    refine ContinuousMap.ext fun z => ?_
    show γ z = (e.symm ⟨back _, hrange_back _⟩).1
    rw [show (⟨back _, hrange_back _⟩ : range c) = e (γ z, ε) from
      Subtype.ext (Subtype.ext (hback _)), Homeomorph.symm_apply_apply]
  · let toK : C(↥(c '' {p | |p.2| < 1})ᶜ, cutComplement V x) :=
      ⟨fun y => ⟨y.1.1, hcutc ▸ ⟨y.1, y.2, rfl⟩⟩, by fun_prop⟩
    convert hnull.comp_right toK using 1
    exact ContinuousMap.ext fun z => Subtype.ext (congrArg Subtype.val (heq z)).symm

end LowDimensionalTopology.Tower
