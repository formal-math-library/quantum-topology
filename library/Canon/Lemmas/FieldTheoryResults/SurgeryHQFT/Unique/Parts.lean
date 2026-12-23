/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid
import Canon.FieldTheoryResults.SurgeryHQFT.Filling

/-!
# Colourings of graphs made of parts of coloured graphs

If every coupon and arc of a ribbon graph comes from one of a family of coloured graphs, with the
same sizes and connections and the same values of the maps along them, then the colourings of the
family give a colouring of the graph.

## Main definitions

* `FieldTheoryResults.HQFTUnique.partArc`: the arc of the family from which an arc comes.
* `FieldTheoryResults.HQFTUnique.IsPartsColouring`: the colouring is that of the parts.

## Main results

* `FieldTheoryResults.HQFTUnique.exists_isPartsColouring`: there is such a colouring.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.HQFTUnique

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {ι : Type}

/-- The arc of a family of graphs from which an arc comes, the coupons coming from coupons of the
same sizes. -/
def partArc (P : ι → Filling S φ) {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (ρ : Fin Γ.coupons → Σ i, Fin (P i).graph.coupons)
    (hs : ∀ c, Γ.size c = (P (ρ c).1).graph.size (ρ c).2) (a : Γ.Arc) :
    Σ i, (P i).graph.Arc :=
  ⟨(ρ a.1).1, (ρ a.1).2, Fin.cast (hs a.1) a.2⟩

/-- The colouring `u` has, on every arc and coupon, the tracks, colour and morphism of the part
from which it comes. -/
structure IsPartsColouring (P : ι → Filling S φ) {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
    {g : C(↥Γ.supportᶜ, X)} (ρ : Fin Γ.coupons → Σ i, Fin (P i).graph.coupons)
    (hs : ∀ c, Γ.size c = (P (ρ c).1).graph.size (ρ c).2) (u : Colouring S φ Γ g) : Prop where
  arcTrack_eq : ∀ a s, u.arcTrack a s =
    (P (partArc P Γ ρ hs a).1).colouring.arcTrack (partArc P Γ ρ hs a).2 s
  couponTrack_eq : ∀ c s, u.couponTrack c s = (P (ρ c).1).colouring.couponTrack (ρ c).2 s
  colour_eq : ∀ a,
    u.colour a = (P (partArc P Γ ρ hs a).1).colouring.colour (partArc P Γ ρ hs a).2
  hom_eq : ∀ c, ∃ h h',
    u.hom c = eqToHom h ≫ (P (ρ c).1).colouring.hom (ρ c).2 ≫ eqToHom h'

/-- **A graph made of parts of coloured graphs is coloured by them.** -/
theorem exists_isPartsColouring (P : ι → Filling S φ) {W : HQFT.Cobordism.{0} 2}
    (Γ : RibbonGraph W) (g : C(↥Γ.supportᶜ, X))
    (ρ : Fin Γ.coupons → Σ i, Fin (P i).graph.coupons)
    (hs : ∀ c, Γ.size c = (P (ρ c).1).graph.size (ρ c).2)
    (hperm : ∀ a, partArc P Γ ρ hs (Γ.perm a) =
      ⟨(partArc P Γ ρ hs a).1, (P _).graph.perm (partArc P Γ ρ hs a).2⟩)
    (hcoupon : ∀ c, ∀ p ∈ box,
      ∀ h : (P (ρ c).1).graph.coupon (ρ c).2 p ∈ (P (ρ c).1).graph.supportᶜ,
      ∃ h', g ⟨Γ.coupon c p, h'⟩ = (P (ρ c).1).map ⟨(P (ρ c).1).graph.coupon (ρ c).2 p, h⟩)
    (harc : ∀ a, ∀ p ∈ box,
      ∀ h : (P (partArc P Γ ρ hs a).1).graph.arc (partArc P Γ ρ hs a).2 p ∈
        (P (partArc P Γ ρ hs a).1).graph.supportᶜ,
      ∃ h', g ⟨Γ.arc a p, h'⟩ = (P (partArc P Γ ρ hs a).1).map
        ⟨(P (partArc P Γ ρ hs a).1).graph.arc (partArc P Γ ρ hs a).2 p, h⟩) :
    ∃ u : Colouring S φ Γ g, IsPartsColouring P ρ hs u := by
  obtain ⟨m, size, pos, perm, cpn, arc, bc, ba, st, en, dc, da, ac⟩ := Γ
  change Fin m → _ at ρ
  change ∀ c, size c = _ at hs
  obtain rfl : size = fun c => (P (ρ c).1).graph.size (ρ c).2 := funext hs
  let Γ : RibbonGraph W := ⟨m, _, pos, perm, cpn, arc, bc, ba, st, en, dc, da, ac⟩
  let A : Γ.Arc → Σ i, (P i).graph.Arc := fun a => ⟨(ρ a.1).1, (ρ a.1).2, a.2⟩
  have hperm' : ∀ a, A (perm a) = ⟨(A a).1, (P (A a).1).graph.perm (A a).2⟩ := hperm
  have hperm_symm : ∀ a, A (perm.symm a) = ⟨(A a).1, (P (A a).1).graph.perm.symm (A a).2⟩ := by
    intro a
    have key : ∀ b : Σ i, (P i).graph.Arc, ∀ b' : Σ i, (P i).graph.Arc,
        b = ⟨b'.1, (P b'.1).graph.perm b'.2⟩ → b' = ⟨b.1, (P b.1).graph.perm.symm b.2⟩ := by
      rintro b ⟨i, z⟩ rfl
      simp
    exact key _ _ (by rw [← hperm', Equiv.apply_symm_apply])
  have hbase : ∀ c, (P (ρ c).1).map ((P (ρ c).1).graph.couponBase (ρ c).2) =
      g (Γ.couponBase c) := fun c =>
    ((hcoupon c _ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      ((P (ρ c).1).graph.couponBase (ρ c).2).2).choose_spec).symm
  have abase : ∀ a, (P (A a).1).map ((P (A a).1).graph.arcBase (A a).2) = g (Γ.arcBase a) :=
    fun a => ((harc a _ ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
      ((P (A a).1).graph.arcBase (A a).2).2).choose_spec).symm
  let colP : (Σ i, (P i).graph.Arc) → C := fun b => (P b.1).colouring.colour b.2
  -- the paths that lie along curves in the boxes move over
  have lc : ∀ c (γ : ℝ → ℝ × ℝ × ℝ), (∀ s : I, γ s ∈ box) → ∀ {y y' : X} (p : Path y y'),
      LiesAlong (P (ρ c).1).map (fun s => (P (ρ c).1).graph.coupon (ρ c).2 (γ s)) p →
      ∀ {z z' : X} (hz : z = y) (hz' : z' = y'),
      LiesAlong g (fun s => cpn c (γ s)) (p.cast hz hz') := by
    intro c γ hγ y y' p hp z z' hz hz' s
    obtain ⟨h, e⟩ := hp s
    obtain ⟨h', e'⟩ := hcoupon c _ (hγ s) h
    exact ⟨h', e.trans e'.symm⟩
  have la : ∀ a (γ : ℝ → ℝ × ℝ × ℝ), (∀ s : I, γ s ∈ box) → ∀ {y y' : X} (p : Path y y'),
      LiesAlong (P (A a).1).map (fun s => (P (A a).1).graph.arc (A a).2 (γ s)) p →
      ∀ {z z' : X} (hz : z = y) (hz' : z' = y'),
      LiesAlong g (fun s => arc a (γ s)) (p.cast hz hz') := by
    intro a γ hγ y y' p hp z z' hz hz' s
    obtain ⟨h, e⟩ := hp s
    obtain ⟨h', e'⟩ := harc a _ (hγ s) h
    exact ⟨h', e.trans e'.symm⟩
  have hI : ∀ s : I, (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => s.2
  have port : ∀ c (i : Fin ((P (ρ c).1).graph.size (ρ c).2)),
      portPlace ((P (ρ c).1).graph.size (ρ c).2) i (1 / 2) ∈ Icc (0 : ℝ) 1 :=
    fun c i => (P (ρ c).1).graph.portPlace_mem ⟨(ρ c).2, i⟩
  have hmer : ∀ s : I, meridianLoop s ∈ box := fun s => by
    refine ⟨⟨?_, ?_⟩, ⟨by norm_num [meridianLoop], by norm_num [meridianLoop]⟩,
      Real.neg_one_le_cos _, Real.cos_le_one _⟩ <;>
      simp only [meridianLoop] <;>
      linarith [Real.sin_le_one (2 * Real.pi * s), Real.neg_one_le_sin (2 * Real.pi * s)]
  have hhalf : ∀ s : I, ((1 / 2 : ℝ), 1 - (s : ℝ) / 2, (1 : ℝ)) ∈ box := fun s =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [hI s], by linarith [hI s]⟩, by norm_num⟩
  have hline : ∀ s : I, ((1 / 2 : ℝ), (s : ℝ), (1 : ℝ)) ∈ box := fun s =>
    ⟨⟨by norm_num, by norm_num⟩, s.2, by norm_num⟩
  have hleg : ∀ (c) (i : Fin ((P (ρ c).1).graph.size (ρ c).2)) (s : I) (y : ℝ),
      y ∈ Icc (0 : ℝ) 1 → ((1 - (s : ℝ)) / 2 +
        s * portPlace ((P (ρ c).1).graph.size (ρ c).2) i (1 / 2), y, (1 : ℝ)) ∈ box := by
    intro c i s y hy
    obtain ⟨h₀, h₁⟩ := port c i
    obtain ⟨s₀, s₁⟩ := hI s
    refine ⟨⟨?_, ?_⟩, hy, by norm_num⟩ <;> nlinarith
  refine ⟨{
    arcTrack := fun a => ((P (A a).1).colouring.arcTrack (A a).2).cast rfl (abase a).symm
    couponTrack := fun c =>
      ((P (ρ c).1).colouring.couponTrack (ρ c).2).cast rfl (hbase c).symm
    degree := fun a => (P (A a).1).colouring.degree (A a).2
    degree_eq := ?_
    colour := fun a => colP (A a)
    colour_mem := fun a => (P (A a).1).colouring.colour_mem (A a).2
    inElem := fun c i => (P (ρ c).1).colouring.inElem (ρ c).2 i
    inElem_eq := ?_
    outElem := fun c j => (P (ρ c).1).colouring.outElem (ρ c).2 j
    outElem_eq := ?_
    hom := fun c => eqToHom ?_ ≫ (P (ρ c).1).colouring.hom (ρ c).2 ≫ eqToHom ?_ },
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun c => ⟨_, _, rfl⟩⟩
  · intro a
    obtain ⟨y, p, l, hp, hl, he⟩ := (P (A a).1).colouring.degree_eq (A a).2
    refine ⟨y, p.cast (abase a).symm rfl, l, la a _ hhalf p hp _ rfl,
      la a _ hmer l hl rfl rfl, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  · intro c i
    obtain ⟨p, hp, he⟩ := (P (ρ c).1).colouring.inElem_eq (ρ c).2 i
    refine ⟨p.cast (hbase c).symm (abase ⟨c, i⟩).symm,
      lc c (fun s => ((1 - s) / 2 + s * portPlace _ i (1 / 2), (1 - s) / 2, 1))
        (fun s => hleg c i s _ ⟨by linarith [hI s], by linarith [hI s]⟩) p hp _ _, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  · intro c j
    let Q : (Σ i, (P i).graph.Arc) → Prop := fun b => ∃ (y : X)
      (p : Path (g (Γ.couponBase c)) y) (q : Path y ((P b.1).map ((P b.1).graph.arcBase b.2))),
      LiesAlong g (fun s => cpn c ((1 - s) / 2 +
        s * portPlace ((P (ρ c).1).graph.size (ρ c).2) j (1 / 2), (1 + s) / 2, 1)) p ∧
      LiesAlong (P b.1).map (fun s => (P b.1).graph.arc b.2 (1 / 2, s, 1)) q ∧
      φ (FundamentalGroup.Concat.mk
        (((((P (ρ c).1).colouring.couponTrack (ρ c).2).cast rfl (hbase c).symm).trans
          (p.trans q)).trans ((P b.1).colouring.arcTrack b.2).symm)) =
        (P (ρ c).1).colouring.outElem (ρ c).2 j
    have h : Q ⟨(ρ c).1, (P (ρ c).1).graph.perm.symm ⟨(ρ c).2, j⟩⟩ := by
      obtain ⟨y, p, q, hp, hq, he⟩ := (P (ρ c).1).colouring.outElem_eq (ρ c).2 j
      refine ⟨y, p.cast (hbase c).symm rfl, q,
        lc c (fun s => ((1 - s) / 2 + s * portPlace _ j (1 / 2), (1 + s) / 2, 1))
          (fun s => hleg c j s _ ⟨by linarith [hI s], by linarith [hI s]⟩) p hp _ rfl, hq, ?_⟩
      refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
      rfl
    rw [← hperm_symm ⟨c, j⟩] at h
    obtain ⟨y, p, q, hp, hq, he⟩ := h
    refine ⟨y, p, q.cast rfl (abase _).symm, hp, la _ (fun s => (1 / 2, s, 1)) hline q hq rfl _, ?_⟩
    refine Eq.trans (congrArg (fun q => φ (FundamentalGroup.Concat.mk q)) (Path.ext ?_)) he
    rfl
  · refine (rowObj_map S colP A _).symm.trans (Eq.trans ?_
      (rowObj_map S colP (Sigma.mk (ρ c).1) _))
    simp only [List.map_ofFn]
    rfl
  · refine Eq.trans ?_ (rowObj_map S colP A _)
    refine (rowObj_map S colP (Sigma.mk (ρ c).1) _).symm.trans ?_
    simp only [List.map_ofFn]
    refine congrArg (fun r => rowObj S colP (List.ofFn r)) (funext fun j => ?_)
    exact Prod.ext rfl (hperm_symm ⟨c, j⟩).symm

end FieldTheoryResults.HQFTUnique

end
