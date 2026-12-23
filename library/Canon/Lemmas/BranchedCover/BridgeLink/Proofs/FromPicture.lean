/-
The link of bridge data over a picture of a code.
-/
import Canon.Lemmas.BranchedCover.BridgeLink.Proofs.Lifts
import Canon.Lemmas.Diagram.Picture.Polygons
import Canon.Lemmas.Diagram.Picture.Resolve
import Canon.Lemmas.Knot.DiagramCarrier
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bridges over a picture

Bridge data fits a partial state of a picture when its arcs make up what the state draws, meet
only in their ends and in the middles of the crossings left, and pass over these crossings above.
Then its link is, up to a homeomorphism of the sphere, every link with a code that the partial
state leads to.

## Main definitions

* `BranchedCover.BridgeLink.Fits`: bridge data fits a state of a picture.

## Main results

* `BranchedCover.BridgeLink.Fits.coarseEquivalent`: the theorem.
-/

open Set Metric Diagram BranchedCover.BridgeModel
open scoped Manifold

noncomputable section

namespace BranchedCover.BridgeLink

/-- The bridge data fits the state `s` of the picture. -/
structure Fits (D : PD) (path : D.Dart → List (ℝ × ℝ)) (loops : List (List (ℝ × ℝ)))
    (s : D.Crossing → Option (Bool × (ℝ × ℝ))) {n : ℕ} (B : BridgeData n) : Prop where
  /-- The arcs make up what the state draws. -/
  union_eq : toPlane '' ((⋃ i, B.upper i) ∪ ⋃ i, B.lower i) = D.stateShadow path loops s
  /-- Upper and lower arcs meet in ends and middles of crossings only. -/
  inter_subset : toPlane '' ((⋃ i, B.upper i) ∩ ⋃ i, B.lower i) ⊆
    toPlane '' range (fun e : Fin n × Bool => B.upperEnd e.1 e.2) ∪
      {p | ∃ c, s c = none ∧ p = D.centre path c}
  /-- The middle of a crossing is no end. -/
  centre_not_end : ∀ c, s c = none →
    D.centre path c ∉ toPlane '' range fun e : Fin n × Bool => B.upperEnd e.1 e.2
  /-- Near the middle of a crossing the over strand is in upper arcs, the under strand in lower
  ones. -/
  near : ∀ c, s c = none → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
    D.frame path c (t, 0) ∈ toPlane '' (⋃ i, B.upper i) ∧
      D.frame path c (0, t) ∈ toPlane '' ⋃ i, B.lower i

theorem toPlane_injective : Function.Injective toPlane := fun _ _ h =>
  Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

variable {D : PD} {path : D.Dart → List (ℝ × ℝ)} {loops : List (List (ℝ × ℝ))}

/-- The frame of a crossing of a picture is a homeomorphism of the plane. -/
theorem exists_homeomorph_frame (h : D.IsPicture path loops) (c : D.Crossing) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), ⇑e = D.frame path c := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight ((path (c, D.overIndex c + 2)).headI - D.centre path c) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight ((path (c, D.overIndex c + 3)).headI - D.centre path c)
  have hfr : ∀ v, D.frame path c v = D.centre path c + L v := fun v => rfl
  have hinj : Function.Injective L := fun v w hvw => h.frame_injective c (by rw [hfr, hfr, hvw])
  refine ⟨(LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addLeft (D.centre path c)), funext fun v => ?_⟩
  rw [hfr]
  rfl

/-- What the partial state without smoothings draws near a crossing: its diagonals. -/
theorem stateShadow_inter_box (h : D.IsPicture path loops) {c : D.Crossing} {v : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1)
    (hp : D.frame path c v ∈ D.stateShadow path loops fun _ => none) : v.1 = 0 ∨ v.2 = 0 := by
  rcases hp with ⟨p, q, hpq, t, ht, he⟩ | hp
  · obtain ⟨-, j, rfl⟩ := h.clear_corner hpq ht hv.le he
    rw [PD.cornerCoord_norm] at hv
    exact absurd hv (lt_irrefl _)
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 hp
    by_cases hcc : c' = c
    · subst hcc
      obtain ⟨w, hw, he⟩ := hc'
      obtain rfl := h.frame_injective c' he
      rcases hw with ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩ <;> simp [PD.segPoint]
    · exact absurd (PD.box_mono (by norm_num) (PD.statePiece_subset_box c' none (fun _ e => nomatch e) hc'))
        (disjoint_left.1 (h.boxes c c' (Ne.symm hcc)) ⟨v, by show |v.1| + |v.2| ≤ 3 / 2; linarith,
          rfl⟩)

namespace Fits

variable {n : ℕ} {B : BridgeData n}

/-- The heights of the polygons of a picture over fitting data. -/
theorem exists_sheets (h : D.IsPicture path loops) (hF : Fits D path loops (fun _ => none) B)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsCompact P)
    (hsh : polygonShadow '' P = D.stateShadow path loops fun _ => none)
    (htwo : ∀ x ∈ P, ∀ y ∈ P, polygonShadow x = polygonShadow y → x ≠ y →
      ∃ c, polygonShadow x = D.centre path c ∧ (x 2 = 1 ∧ y 2 = 0 ∨ x 2 = 0 ∧ y 2 = 1))
    (hstrand : ∀ c, ∀ t ∈ Icc (-1 : ℝ) 1, atHeight (D.frame path c (t, 0)) 1 ∈ P ∧
      atHeight (D.frame path c (0, t)) 0 ∈ P) :
    ∃ hgt : Bool → ℝ × ℝ → ℝ,
      ContinuousOn (hgt true) (toPlane '' ⋃ i, B.upper i) ∧
      ContinuousOn (hgt false) (toPlane '' ⋃ i, B.lower i) ∧
      (∀ c, hgt true (D.centre path c) = 1 ∧ hgt false (D.centre path c) = 0) ∧
      (∀ p ∈ toPlane '' (⋃ i, B.upper i) ∩ toPlane '' (⋃ i, B.lower i),
        (∀ c, p ≠ D.centre path c) → hgt true p = hgt false p) ∧
      P = (fun p => atHeight p (hgt true p)) '' (toPlane '' ⋃ i, B.upper i) ∪
        (fun p => atHeight p (hgt false p)) '' (toPlane '' ⋃ i, B.lower i) := by
  classical
  set U := fun i : Bool => toPlane '' if i then ⋃ j, B.upper j else ⋃ j, B.lower j
  have hU : ∀ i, IsCompact (U i) := fun i => by
    cases i
    · exact (isCompact_iUnion fun j => (B.isArc_lower j).isCompact).image continuous_toPlane
    · exact (isCompact_iUnion fun j => (B.isArc_upper j).isCompact).image continuous_toPlane
  have hS : ∀ p, p ∈ U true ∨ p ∈ U false ↔ p ∈ D.stateShadow path loops fun _ => none := fun p => by
    rw [← hF.union_eq, image_union]
    rfl
  set top : Bool → ℝ := fun i => if i then 1 else 0
  set hgt : Bool → ℝ × ℝ → ℝ := fun i p => if ∃ c, p = D.centre path c then top i
    else (Function.invFunOn polygonShadow P p) 2
  have hcentre : ∀ i c, hgt i (D.centre path c) = top i := fun i c => if_pos ⟨c, rfl⟩
  have hother : ∀ i, ∀ x ∈ P, (∀ c, polygonShadow x ≠ D.centre path c) →
      hgt i (polygonShadow x) = x 2 := fun i x hx hne => by
    rw [show hgt i (polygonShadow x) = _ from if_neg fun ⟨c, hc⟩ => hne c hc]
    by_contra hne'
    obtain ⟨hm, heq⟩ : Function.invFunOn polygonShadow P (polygonShadow x) ∈ P ∧
        polygonShadow (Function.invFunOn polygonShadow P (polygonShadow x)) = polygonShadow x :=
      ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    obtain ⟨c, hc, -⟩ := htwo x hx _ hm heq.symm fun e => hne' (by rw [← e])
    exact hne c hc
  have hmid : ∀ c, D.centre path c ∈ U true ∧ D.centre path c ∈ U false ∧
      atHeight (D.centre path c) 1 ∈ P ∧ atHeight (D.centre path c) 0 ∈ P := fun c => by
    obtain ⟨δ, hδ, hd⟩ := hF.near c rfl
    obtain ⟨a, b⟩ := hd 0 (by rw [abs_zero]; exact hδ.le)
    obtain ⟨a', b'⟩ := hstrand c 0 ⟨by norm_num, by norm_num⟩
    rw [PD.frame_zero] at a b a' b'
    exact ⟨a, b, a', b'⟩
  have hval : ∀ c, ∀ x ∈ P, polygonShadow x = D.centre path c → x 2 = 0 ∨ x 2 = 1 := by
    intro c x hx hc
    by_cases he : x = atHeight (D.centre path c) 1
    · exact Or.inr (by rw [he]; rfl)
    · obtain ⟨-, -, h2 | h2⟩ := htwo x hx _ (hmid c).2.2.1 (by rw [hc]; rfl) he
      exacts [Or.inr h2.1, Or.inl h2.1]
  have hmem : ∀ i, ∀ p ∈ U i, atHeight p (hgt i p) ∈ P := by
    intro i p hp
    by_cases hc : ∃ c, p = D.centre path c
    · obtain ⟨c, rfl⟩ := hc
      rw [hcentre]
      cases i
      exacts [(hmid c).2.2.2, (hmid c).2.2.1]
    · obtain ⟨x, hx, rfl⟩ : p ∈ polygonShadow '' P := by
        rw [hsh, ← hS]
        cases i
        exacts [Or.inr hp, Or.inl hp]
      rwa [hother i x hx fun c hc' => hc ⟨c, hc'⟩, atHeight_shadow]
  -- the middles are isolated among the points at the other height
  have hiso : ∀ (i : Bool) c, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ D.centre path c ∈ O ∧
      ∀ x ∈ P, polygonShadow x ∈ U i → polygonShadow x ∈ O →
        polygonShadow x ≠ D.centre path c → x 2 = top i := by
    intro i c
    obtain ⟨e, he⟩ := exists_homeomorph_frame h c
    obtain ⟨δ, hδ, hd⟩ := hF.near c rfl
    set bad := (toPlane '' range (fun e : Fin n × Bool => B.upperEnd e.1 e.2) ∪
      range fun c' => D.centre path c') \ {D.centre path c}
    have hbad : IsClosed bad :=
      (((finite_range _).image toPlane).union (finite_range _)).sdiff.isClosed
    refine ⟨e '' {v | |v.1| + |v.2| < min 1 δ} ∩ badᶜ, (e.isOpenMap _ (isOpen_lt
      (by fun_prop) continuous_const)).inter hbad.isOpen_compl, ⟨⟨(0, 0), ?_, ?_⟩, fun hm => ?_⟩, ?_⟩
    · show |(0 : ℝ)| + |(0 : ℝ)| < min 1 δ
      simpa using hδ
    · rw [he, PD.frame_zero]
    · exact hm.2 rfl
    intro x hx hxU hxO hxc
    obtain ⟨⟨v, hv, hev⟩, hxbad⟩ := hxO
    rw [he] at hev
    have hv1 : |v.1| + |v.2| < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv2 : |v.1| + |v.2| < δ := lt_of_lt_of_le hv (min_le_right _ _)
    have hboth : ¬ (polygonShadow x ∈ U true ∧ polygonShadow x ∈ U false) := by
      rintro ⟨⟨z, hz, e1⟩, ⟨z', hz', e2⟩⟩
      obtain rfl := toPlane_injective (e1.trans e2.symm)
      refine hxbad ⟨?_, hxc⟩
      rcases hF.inter_subset ⟨z, ⟨hz, hz'⟩, e1⟩ with h' | ⟨c', -, h'⟩
      exacts [Or.inl h', Or.inr ⟨c', h'.symm⟩]
    have hP' : ∀ z, atHeight (polygonShadow x) z ∈ P → x 2 = z := fun z hz => by
      by_contra hne
      obtain ⟨c', hc', -⟩ := htwo x hx _ hz rfl fun e' => hne (by rw [e']; rfl)
      exact hxbad ⟨Or.inr ⟨c', hc'.symm⟩, hxc⟩
    rcases stateShadow_inter_box h hv1 (by rw [hev, ← hsh]; exact ⟨x, hx, rfl⟩) with h0 | h0
    · obtain ⟨v1, v2⟩ := v
      simp only at h0
      subst h0
      simp only [abs_zero, zero_add] at hv1 hv2
      have hst := (hstrand c v2 (abs_le.1 hv1.le)).2
      have hlo : polygonShadow x ∈ U false := hev ▸ (hd v2 hv2.le).2
      rw [hev] at hst
      cases i
      · exact hP' _ hst
      · exact absurd ⟨hxU, hlo⟩ hboth
    · obtain ⟨v1, v2⟩ := v
      simp only at h0
      subst h0
      simp only [abs_zero, add_zero] at hv1 hv2
      have hst := (hstrand c v1 (abs_le.1 hv1.le)).1
      have hup : polygonShadow x ∈ U true := hev ▸ (hd v1 hv2.le).1
      rw [hev] at hst
      cases i
      · exact absurd ⟨hup, hxU⟩ hboth
      · exact hP' _ hst
  have hcont : ∀ i, ContinuousOn (hgt i) (U i) := by
    intro i
    refine continuousOn_of_isCompact_graph (hP.of_isClosed_subset ?_ ?_)
    swap
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem i p hp
    choose O hO hcO hOval using hiso i
    have hT : (fun p => atHeight p (hgt i p)) '' U i =
        (P ∩ polygonShadow ⁻¹' U i) ∩
          ⋂ c, {x | 1 / 2 ≤ |x 2 - (1 - top i)|} ∪ polygonShadow ⁻¹' (O c)ᶜ := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨hmem i p hp, hp⟩, mem_iInter.2 fun c => ?_⟩
        by_cases hpO : p ∈ O c
        · left
          have : hgt i p = top i := by
            by_cases hpc : p = D.centre path c
            · rw [hpc, hcentre]
            · exact hOval c _ (hmem i p hp) hp hpO hpc
          show 1 / 2 ≤ |hgt i p - (1 - top i)|
          rw [this]
          cases i <;> norm_num [top]
        · exact Or.inr hpO
      · rintro ⟨⟨hx, hxU⟩, hall⟩
        refine ⟨polygonShadow x, hxU, ?_⟩
        show atHeight (polygonShadow x) (hgt i (polygonShadow x)) = x
        by_cases hc : ∃ c, polygonShadow x = D.centre path c
        · obtain ⟨c, hc⟩ := hc
          rw [hc, hcentre]
          rcases mem_iInter.1 hall c with h2 | h2
          · conv_rhs => rw [← atHeight_shadow x, hc]
            congr 1
            rcases hval c x hx hc with e | e <;> simp only [mem_ofPred_eq, e] at h2 <;>
              cases i <;> simp only [top, Bool.false_eq_true, if_true, if_false] at h2 ⊢ <;>
              first | (norm_num at h2; done) | norm_num [e]
          · exact absurd (show polygonShadow x ∈ O c from hc ▸ hcO c) h2
        · rw [hother i x hx fun c hc' => hc ⟨c, hc'⟩, atHeight_shadow]
    rw [hT]
    refine ((hP.isClosed.inter ((hU i).isClosed.preimage continuous_polygonShadow))).inter
      (isClosed_iInter fun c => IsClosed.union ?_ ((hO c).isClosed_compl.preimage
        continuous_polygonShadow))
    exact isClosed_le continuous_const
      (((PiLp.continuous_apply 2 _ 2).sub continuous_const).abs)
  refine ⟨hgt, hcont true, hcont false, fun c => ⟨hcentre true c, hcentre false c⟩,
    fun p _ hne => ?_, ?_⟩
  · show (if _ then _ else _) = if _ then _ else _
    rw [if_neg fun ⟨c, hc⟩ => hne c hc, if_neg fun ⟨c, hc⟩ => hne c hc]
  · refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
    · by_cases hc : ∃ c, polygonShadow x = D.centre path c
      · obtain ⟨c, hc⟩ := hc
        rcases hval c x hx hc with e | e
        · exact Or.inr ⟨_, (hmid c).2.1, (atHeight_shadow x) ▸ by
            show atHeight _ _ = _; rw [hcentre, hc, e]; rfl⟩
        · exact Or.inl ⟨_, (hmid c).1, (atHeight_shadow x) ▸ by
            show atHeight _ _ = _; rw [hcentre, hc, e]; rfl⟩
      · rcases (hS (polygonShadow x)).2 (hsh ▸ ⟨x, hx, rfl⟩) with hu | hu
        · exact Or.inl ⟨_, hu, by
            show atHeight _ _ = x
            rw [hother true x hx fun c hc' => hc ⟨c, hc'⟩, atHeight_shadow]⟩
        · exact Or.inr ⟨_, hu, by
            show atHeight _ _ = x
            rw [hother false x hx fun c hc' => hc ⟨c, hc'⟩, atHeight_shadow]⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem true p hp
    · rintro _ ⟨p, hp, rfl⟩
      exact hmem false p hp

/-- Bridges over a picture, no crossing smoothed. -/
theorem coarseEquivalent_none (h : D.IsPicture path loops)
    (hF : Fits D path loops (fun _ => none) B) {k : ℕ} {o : D.Orientation}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : D.IsDiagramOfSphere o K) : Knot.CoarseEquivalent K.carrier B.carrier := by
  obtain ⟨k', m, v, hv, hc, hsh, htwo, hstrand⟩ := h.exists_isDiagramOfPolygons
  obtain ⟨hgt, hct, hcf, hmid, hsame, hP⟩ := exists_sheets h hF hc hsh htwo hstrand
  set U : Bool → Set (ℝ × ℝ) := fun i => toPlane '' if i then ⋃ j, B.upper j else ⋃ j, B.lower j
  set g : Bool → ℝ × ℝ → ℝ := fun i p =>
    (if i then (1 : ℝ) else -1) * verticalHeight B (Complex.equivRealProdCLM.symm p)
  have hgz : ∀ z, verticalHeight B (Complex.equivRealProdCLM.symm (toPlane z)) =
      verticalHeight B z := fun z => congrArg _ (Complex.equivRealProdCLM.symm_apply_apply z)
  have hgc : ∀ i, Continuous (g i) := fun i => continuous_const.mul
    ((continuous_verticalHeight B).comp Complex.equivRealProdCLM.symm.continuous)
  have hU : ∀ i, IsCompact (U i) := fun i => by
    cases i
    · exact (isCompact_iUnion fun j => (B.isArc_lower j).isCompact).image continuous_toPlane
    · exact (isCompact_iUnion fun j => (B.isArc_upper j).isCompact).image continuous_toPlane
  have hh : ∀ i, ContinuousOn (hgt i) (U i) := fun i => by
    cases i
    exacts [hcf, hct]
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_sheets hU hh (fun i => (hgc i).continuousOn)
    ((finite_range (D.centre path)).subset fun p hp => by
      by_contra hne
      exact hp.2 (hsame p hp.1 fun c hc' => hne ⟨c, hc'.symm⟩))
    (by
      rintro p ⟨⟨z, hz, rfl⟩, ⟨z', hz', e⟩⟩
      obtain rfl := toPlane_injective e
      have hn : 0 < n := by
        obtain ⟨j, -⟩ := mem_iUnion.1 hz
        exact j.pos
      have hzero := verticalHeight_eq_zero_iff B hn z'
      by_cases hc' : ∃ c, toPlane z' = D.centre path c
      · obtain ⟨c, hcz⟩ := hc'
        right
        have hne : verticalHeight B z' ≠ 0 := fun e0 => by
          obtain ⟨i, b, hi⟩ := hzero.1 e0
          exact hF.centre_not_end c rfl ⟨z', ⟨(i, b), hi.symm⟩, hcz⟩
        have hpos := lt_of_le_of_ne (verticalHeight_nonneg B z') hne.symm
        refine ⟨?_, ?_⟩
        · rw [hcz, (hmid c).1, (hmid c).2]
          exact zero_lt_one
        · simp only [g, hgz, if_true, Bool.false_eq_true, if_false]
          linarith
      · left
        refine ⟨hsame _ ⟨⟨z', hz, rfl⟩, ⟨z', hz', rfl⟩⟩ fun c e => hc' ⟨c, e⟩, ?_⟩
        rcases hF.inter_subset ⟨z', ⟨hz, hz'⟩, rfl⟩ with ⟨w, ⟨⟨i, b⟩, rfl⟩, hw⟩ | ⟨c, -, e⟩
        · obtain rfl := toPlane_injective hw
          simp [g, hgz, hzero.2 ⟨i, b, rfl⟩]
        · exact absurd ⟨c, e⟩ hc')
  have himg : Φ '' polygonCarrier v = verticalLink B := by
    rw [hP]
    refine hΦ.trans ?_
    simp only [U, g, if_true, Bool.false_eq_true, if_false, image_image, hgz, one_mul, neg_mul]
    rfl
  obtain ⟨Ψ₁, hΨ₁, -⟩ := Knot.exists_homeomorph_sphere_stereoInv Φ
  obtain ⟨Ψ₂, hΨ₂⟩ := exists_homeomorph_verticalLink B
  obtain ⟨χ, hχ⟩ := hK.coarseEquivalent_polygonCarrier hv
  refine ⟨(χ.trans Ψ₁).trans Ψ₂, ?_⟩
  show (fun x => Ψ₂ (Ψ₁ (χ x))) '' K.carrier = _
  rw [← image_image (fun y => Ψ₂ (Ψ₁ y)) χ, hχ, image_image]
  simp only [hΨ₁]
  rw [← image_image (fun y => Ψ₂ (Knot.stereoInv y)) Φ, himg, ← image_image Ψ₂ Knot.stereoInv,
    hΨ₂]

/-- **The link of bridges over a picture.**  Bridge data that fits a partial state has as link
every link with a code that the partial state leads to. -/
theorem coarseEquivalent (h : D.IsPicture path loops) {s : D.Crossing → Option (Bool × (ℝ × ℝ))}
    (hsc : ∀ c x, s c = some x → PD.IsScale x.2) (hF : Fits D path loops s B) {E : PD}
    (hE : D.IsResolution (fun c => (s c).map Prod.fst) E) {k : ℕ} {o : E.Orientation}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (hK : E.IsDiagramOfSphere o K) : Knot.CoarseEquivalent K.carrier B.carrier := by
  obtain ⟨path', loops', r, h', -, hkeep, hf, hsh⟩ :=
    h.exists_of_isResolution hE (fun _ => rfl) hsc
  have hc : ∀ x, E.centre path' x = D.centre path (r x) := fun x => by
    rw [← PD.frame_zero, ← PD.frame_zero, hf]
  refine coarseEquivalent_none h' ⟨hF.union_eq.trans hsh.symm, fun p hp => ?_,
    fun x _ => hc x ▸ hF.centre_not_end _ ((hkeep _).2 ⟨x, rfl⟩), fun x _ => ?_⟩ hK
  · rcases hF.inter_subset hp with hp | ⟨c, hs, rfl⟩
    · exact Or.inl hp
    · obtain ⟨x, rfl⟩ := (hkeep c).1 hs
      exact Or.inr ⟨x, rfl, (hc x).symm⟩
  · simp only [hf]
    exact hF.near _ ((hkeep _).2 ⟨x, rfl⟩)

end Fits

end BranchedCover.BridgeLink
