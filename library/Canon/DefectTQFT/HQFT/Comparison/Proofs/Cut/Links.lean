/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageColourings

/-!
# Equal points of a cut book are linked through the seam

A relation on the points of the tetrahedra of a cut book that contains its gluing, is closed, links
the two free faces at a triangle of the cut where this is outside a region, and links free faces of
one kind over one point of the region, links any two points with one image.  Off the binding this
follows from the gluing of the book; on the binding the stages are followed down to the first and
the runs of the monodromy outside the region are followed there.

## Main definitions

* `FieldTheoryResults.CutBook.facePoint`: a point of a face.
* `FieldTheoryResults.CutBook.IsSeamLink`: such a relation.

## Main results

* `FieldTheoryResults.CutBook.IsSeamLink.rel_of_eq`: it links points with one image.
-/

open Set Function
open Relation (EqvGen)
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.CutBook

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N]
  {U : Set Y} {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)}
  {f : C(Y × Icc (0 : ℝ) 1, M)} {g : C(Y × Icc (0 : ℝ) 1, N)}

/-- A point of a face of a tetrahedron. -/
def facePoint (a : Fin L.flips × Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    Fin L.flips × stdSimplex ℝ (Fin 4) :=
  (a.1, stdSimplex.map a.2.succAbove q)

variable [T2Space M] [T2Space N] (hf : IsBookMap U μ f) (hg : L.IsCutMap S f g)

omit [T2Space M] in
include hf in
/-- The free faces at a triangle of the cut are partners in the book. -/
theorem partner_lastFace {i : Fin L.size} (hi : i ∈ S) :
    L.partner (lastFace L i) = firstFace L i ∧ L.partner (firstFace L i) = lastFace L i := by
  have hlast : ¬ L.IsLower (lastFace L i) := fun h =>
    absurd (atStage_lower (atStage_sideFace L L.flips i) h).1 (not_le.2 (lastFace L i).1.isLt)
  have hfirst : L.IsLower (firstFace L i) := by_contra fun h =>
    Nat.not_lt_zero _ (atStage_upper (atStage_sideFace L 0 (L.closing i)) h).1
  obtain ⟨-, e, -⟩ := atStage_upper (atStage_sideFace L L.flips i) hlast
  have hcut : L.IsCut S (lastFace L i) := (isCut_iff L S _).2 ⟨i, hi, Or.inl rfl⟩
  have key : L.partner (lastFace L i) = firstFace L i := by
    refine L.atFace_unique (k := (L.stageOf (lastFace L i)).1) (i := i) ?_ ?_
      (iff_of_true (((L.partner_spec _).2.2).2 hlast) hfirst)
    · have := (L.partner_spec (lastFace L i)).2.1
      rwa [show (L.stageOf (lastFace L i)).2 = i from e] at this
    · refine Or.inr (Or.inl ⟨fun l hl => ?_, atStage_sideFace L 0 (L.closing i)⟩)
      rcases hcut with ⟨hl', -⟩ | ⟨-, hK, -⟩
      · exact absurd hl' hlast
      · rw [show (L.stageOf (lastFace L i)).2 = i from e] at hK
        refine hK l (Fin.lt_def.2 ?_)
        have hs : (L.stageOf (lastFace L i)).1 = (lastFace L i).1 + 1 := by
          obtain ⟨b, hb⟩ := (eq_lowerFace_or_eq_upperFace (L.order (lastFace L i).1)
            (lastFace L i).2).resolve_left hlast
          rw [show lastFace L i = ((lastFace L i).1, upperFace (L.order (lastFace L i).1) b) from
            Prod.ext rfl hb, L.stageOf_upperFace]
        rw [hs] at hl
        omega
  exact ⟨key, key ▸ L.partner_partner hf (lastFace L i)⟩

/-- **A relation that links through the seam**, relative to a region `K` of the page. -/
structure IsSeamLink (K : Set Y)
    (Rel : Fin L.flips × stdSimplex ℝ (Fin 4) → Fin L.flips × stdSimplex ℝ (Fin 4) → Prop) :
    Prop where
  equiv : Equivalence Rel
  glue : ∀ x x', (L.cutSystem hf hg).Glue x x' → Rel x x'
  closed : ∀ t t', IsClosed {z : stdSimplex ℝ (Fin 4) × stdSimplex ℝ (Fin 4) |
    Rel (t, z.1) (t', z.2)}
  edge : ∀ i ∈ S, ∀ q, L.tri 0 (L.closing i) q ∉ K →
    Rel (facePoint (lastFace L i) q) (facePoint (firstFace L i) q)
  side : ∀ i ∈ S, ∀ i' ∈ S, ∀ q q', L.tri 0 (L.closing i) q = L.tri 0 (L.closing i') q' →
    L.tri 0 (L.closing i) q ∈ K →
    Rel (facePoint (firstFace L i) q) (facePoint (firstFace L i') q') ∧
      Rel (facePoint (lastFace L i) q) (facePoint (lastFace L i') q')

namespace IsSeamLink

variable {hf hg} {K : Set Y}
  {Rel : Fin L.flips × stdSimplex ℝ (Fin 4) → Fin L.flips × stdSimplex ℝ (Fin 4) → Prop}
  (hR : IsSeamLink hf hg K Rel)

include hR in
/-- Chains of glued faces of the cut book are links. -/
theorem of_eqvGen {x x' : Fin L.flips × stdSimplex ℝ (Fin 4)}
    (h : EqvGen (L.cutSystem hf hg).Glue x x') : Rel x x' := by
  induction h with
  | rel a b hab => exact hR.glue a b hab
  | refl a => exact hR.equiv.refl a
  | symm a b _ ih => exact hR.equiv.symm ih
  | trans a b c _ _ ih ih' => exact hR.equiv.trans ih ih'

include hR in
/-- Faces on one side of the seam at a triangle are linked. -/
theorem atSide {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a b : Fin L.flips × Fin 4}
    (ha : AtSide L S k i a) (hb : AtSide L S k i b) (q : stdSimplex ℝ (Fin 3)) :
    Rel (facePoint a q) (facePoint b q) := by
  let s : Setoid (Fin L.flips × stdSimplex ℝ (Fin 4)) := ⟨Rel, hR.equiv⟩
  refine Quotient.exact (s := s) (eq_of_atSide hf
    (φ := fun a => Quotient.mk s (facePoint a q)) (fun a hc => Quotient.sound ?_) hk ha hb)
  exact hR.equiv.symm (hR.glue _ _ ⟨a.2, (L.partner a).2, q, if_neg hc, rfl, rfl⟩)

include hR in
/-- A kept triangle carries its link to the next stage. -/
theorem keeps (l : Fin L.flips) {i : Fin L.size} (h : L.Keeps l i) (q : stdSimplex ℝ (Fin 3)) :
    Rel (facePoint (sideFace L l i) q) (facePoint (sideFace L (l + 1) i) q) :=
  hR.atSide l.isLt (AtSide.succ (Or.inl (atStage_sideFace L l i)) h)
    (Or.inl (atStage_sideFace L _ i)) q

omit [T2Space M] in
/-- **The faces at the ends of the seam** over the page at the start and at the end. -/
theorem cellMap_sideFace (i : Fin L.size) (q : stdSimplex ℝ (Fin 3)) :
    hg.cellMap hf (sideFace L 0 i).1 (stdSimplex.map (sideFace L 0 i).2.succAbove q) =
        g (L.tri 0 i q, 0) ∧
      hg.cellMap hf (sideFace L L.flips i).1
          (stdSimplex.map (sideFace L L.flips i).2.succAbove q) = g (L.tri L.flips i q, 1) := by
  refine ⟨?_, ?_⟩
  · refine congrFun (Continuous.ext_on
      (f := fun q => hg.cellMap hf (sideFace L 0 i).1
        (stdSimplex.map (sideFace L 0 i).2.succAbove q))
      (g := fun q => g (L.tri 0 i q, 0)) Layering.dense_pos_simplex
      ((map_continuous _).comp (stdSimplex.continuous_map _))
      (g.continuous.comp ((L.tri 0 i).continuous.prodMk continuous_const)) fun q hq => ?_) q
    have h1 := atStage_sideFace L 0 i
    have hl : L.IsLower (sideFace L 0 i) := by_contra fun h =>
      Nat.not_lt_zero _ (atStage_upper h1 h).1
    rcases h1 with ⟨b, hb, he, -, hK⟩ | ⟨b, -, -, hk, -⟩
    · have e0 : L.stageOf (sideFace L 0 i) = ((sideFace L 0 i).1.val, i) := by
        rw [show sideFace L 0 i = ((sideFace L 0 i).1, lowerFace (L.order (sideFace L 0 i).1) b)
          from Prod.ext rfl hb, L.stageOf_lowerFace]
        exact Prod.ext rfl he
      show hg.cellMap hf _ _ = _
      rw [hg.cellMap_face hf _ hq, e0, ← L.stagePoint_eq_of_keeps g (Nat.zero_le _)
        (sideFace L 0 i).1.isLt.le (fun l _ h => hK l (Nat.zero_le _) h) hq]
      exact congrArg g (Prod.ext rfl (Subtype.ext ((L.stageHeight_coe (Nat.zero_le _) _).trans
        (L.height_zero _))))
    · exact absurd hk (Nat.not_lt_zero _)
  · refine congrFun (Continuous.ext_on
      (f := fun q => hg.cellMap hf (sideFace L L.flips i).1
        (stdSimplex.map (sideFace L L.flips i).2.succAbove q))
      (g := fun q => g (L.tri L.flips i q, 1)) Layering.dense_pos_simplex
      ((map_continuous _).comp (stdSimplex.continuous_map _))
      (g.continuous.comp ((L.tri L.flips i).continuous.prodMk continuous_const)) fun q hq => ?_) q
    rcases atStage_sideFace L L.flips i with ⟨b, -, -, hk, -⟩ | ⟨b, hb, he, hj, hK⟩
    · exact absurd hk (not_le.2 (sideFace L L.flips i).1.isLt)
    · have e1 : L.stageOf (sideFace L L.flips i) = ((sideFace L L.flips i).1.val + 1, i) := by
        rw [show sideFace L L.flips i = ((sideFace L L.flips i).1,
          upperFace (L.order (sideFace L L.flips i).1) b) from Prod.ext rfl hb, L.stageOf_upperFace]
        exact Prod.ext rfl he
      show hg.cellMap hf _ _ = _
      rw [hg.cellMap_face hf _ hq, e1, L.stagePoint_eq_of_keeps g hj le_rfl
        (fun l h h' => hK l (Fin.lt_def.2 (by omega)) h') hq]
      exact congrArg g (Prod.ext rfl (Subtype.ext ((L.stageHeight_coe le_rfl _).trans
        (L.height_flips _ (L.tri_mem _ le_rfl i q hq)))))

variable (hgl : (L.system hf).IsGlued) (hmap : MapsTo μ Uᶜ Uᶜ)
  (hsplit : ∀ p ∈ U, μ p ∈ K → g (p, 1) ≠ g (μ p, 0))

/-- The free faces of a triangle of the cut, in the cut book and in the book. -/
theorem seam_images (i : Fin L.size) (hi : i ∈ S) (q : stdSimplex ℝ (Fin 3)) :
    hg.cellMap hf (firstFace L i).1 (stdSimplex.map (firstFace L i).2.succAbove q) =
        g (L.tri 0 (L.closing i) q, 0) ∧
      hg.cellMap hf (lastFace L i).1 (stdSimplex.map (lastFace L i).2.succAbove q) =
        g (L.tri L.flips i q, 1) ∧
      L.cellMap hf (firstFace L i).1 (stdSimplex.map (firstFace L i).2.succAbove q) =
        f (L.tri 0 (L.closing i) q, 0) ∧
      L.cellMap hf (lastFace L i).1 (stdSimplex.map (lastFace L i).2.succAbove q) =
        f (L.tri 0 (L.closing i) q, 0) := by
  have h₁ := (cellMap_sideFace (hf := hf) (hg := hg) (L.closing i) q).1
  have h₂ := (cellMap_sideFace (hf := hf) (hg := hg) i q).2
  refine ⟨h₁, h₂, hg.factor _ _ h₁, ?_⟩
  refine ((L.system hf).cell_face (lastFace L i) (firstFace L i) ?_ q).trans (hg.factor _ _ h₁)
  exact congrArg some (partner_lastFace hf hi).1

include hR hgl hmap hsplit in
/-- **Off the binding points with one image are linked.** -/
theorem rel_of_mem {x x' : Fin L.flips × stdSimplex ℝ (Fin 4)}
    (h : hg.cellMap hf x.1 x.2 = hg.cellMap hf x'.1 x'.2) {p : Y} (hp : p ∈ U)
    {t : Icc (0 : ℝ) 1} (hx : hg.cellMap hf x.1 x.2 = g (p, t)) : Rel x x' := by
  have hfx : L.cellMap hf x.1 x.2 = f (p, t) := hg.factor _ _ hx
  have hy : ∀ {y : Y}, f (y, 0) = f (p, t) → y ∈ U := fun {y} e => by
    rcases (hf.eq_iff p hp y t 0).1 e.symm with ⟨e', -⟩ | ⟨-, -, e'⟩ | ⟨-, h1, -⟩
    exacts [e' ▸ hp, e' ▸ hf.mapsTo hp, absurd h1 zero_ne_one]
  by_cases hgood : ∀ i ∈ S, ∀ q,
      f (L.tri 0 (L.closing i) q, 0) = f (p, t) → L.tri 0 (L.closing i) q ∉ K
  · have key : ∀ a b, EqvGen (L.system hf).Glue a b → L.cellMap hf a.1 a.2 = f (p, t) →
        Rel a b := by
      intro a b e
      induction e with
      | rel a b hab =>
        intro ha
        obtain ⟨a₁, _⟩ := a
        obtain ⟨b₁, _⟩ := b
        obtain ⟨j, j', q, hm, rfl, rfl⟩ := hab
        have hpart : L.partner (a₁, j) = (b₁, j') := Option.some.inj hm
        by_cases hc : L.IsCut S (a₁, j)
        · obtain ⟨i, hi, ea | ea⟩ := (isCut_iff L S _).1 hc
          · have eb : (b₁, j') = firstFace L i := hpart.symm.trans
              ((congrArg L.partner ea).trans (partner_lastFace hf hi).1)
            refine (congrArg₂ (fun c d => Rel (facePoint c q) (facePoint d q)) ea eb).mpr
              (hR.edge i hi q (hgood i hi q ?_))
            exact ((seam_images (hf := hf) (hg := hg) i hi q).2.2.2.symm.trans (congrArg
              (fun c : Fin L.flips × Fin 4 => L.cellMap hf c.1 (stdSimplex.map c.2.succAbove q))
              ea).symm).trans ha
          · have eb : (b₁, j') = lastFace L i := hpart.symm.trans
              ((congrArg L.partner ea).trans (partner_lastFace hf hi).2)
            refine (congrArg₂ (fun c d => Rel (facePoint c q) (facePoint d q)) ea eb).mpr
              (hR.equiv.symm (hR.edge i hi q (hgood i hi q ?_)))
            exact ((seam_images (hf := hf) (hg := hg) i hi q).2.2.1.symm.trans (congrArg
              (fun c : Fin L.flips × Fin 4 => L.cellMap hf c.1 (stdSimplex.map c.2.succAbove q))
              ea).symm).trans ha
        · exact hR.glue _ _ ⟨j, j', q, (if_neg hc).trans (congrArg some hpart), rfl, rfl⟩
      | refl a => exact fun _ => hR.equiv.refl a
      | symm a b hab ih =>
        exact fun hb => hR.equiv.symm (ih ((TetraSystem.eq_of_eqvGen_cell hab).trans hb))
      | trans a b c hab _ ih ih' =>
        exact fun ha => hR.equiv.trans (ih ha)
          (ih' ((TetraSystem.eq_of_eqvGen_cell hab).symm.trans ha))
    exact key x x' (hgl x x' (hg.bookCell_eq hf h)) hfx
  push Not at hgood
  obtain ⟨i₀, hi₀, q₀, he₀, hK₀⟩ := hgood
  rcases (L.isGluedOffRim_cutSystem hf hg hgl) x x' h with e | ⟨hx₁, hx₂⟩
  · exact hR.of_eqvGen e
  have endpoint : ∀ {z}, RimSystem.ReachesRim (L.cutSystem hf hg) z →
      L.cellMap hf z.1 z.2 = f (p, t) → ∃ i ∈ S, ∃ q,
        L.tri 0 (L.closing i) q = L.tri 0 (L.closing i₀) q₀ ∧
        ((Rel z (facePoint (firstFace L i) q) ∧
            hg.cellMap hf z.1 z.2 = g (L.tri 0 (L.closing i) q, 0)) ∨
          Rel z (facePoint (lastFace L i) q) ∧
            hg.cellMap hf z.1 z.2 = g (L.tri L.flips i q, 1)) := by
    rintro z ⟨⟨a₁, v⟩, he, j, hv, hm⟩ hz
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq j v hv
    have hcell : hg.cellMap hf z.1 z.2 = hg.cellMap hf a₁ (stdSimplex.map j.succAbove q) :=
      TetraSystem.eq_of_eqvGen_cell he
    obtain ⟨i, hi, ea⟩ := (isCut_iff L S (a₁, j)).1 (Layering.cutMate_eq_none.1 hm)
    obtain ⟨g₁, g₂, f₁, f₂⟩ := seam_images (hf := hf) (hg := hg) i hi q
    have hY : L.cellMap hf a₁ (stdSimplex.map j.succAbove q) = f (p, t) :=
      (hg.bookCell_eq hf hcell).symm.trans hz
    refine ⟨i, hi, q, ?_, ?_⟩
    · have e : f (L.tri 0 (L.closing i) q, 0) = f (L.tri 0 (L.closing i₀) q₀, 0) := by
        rw [he₀, ← hY]
        rcases ea with ea | ea <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ea
        exacts [f₂.symm, f₁.symm]
      rcases (hf.eq_iff _ (hy (e.trans he₀)) _ 0 0).1 e with ⟨e', -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩
      exacts [e', absurd h1 zero_ne_one, absurd h1 zero_ne_one]
    · rcases ea with ea | ea <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ea
      · exact Or.inr ⟨hR.of_eqvGen he, hcell.trans g₂⟩
      · exact Or.inl ⟨hR.of_eqvGen he, hcell.trans g₁⟩
  obtain ⟨i, hi, q, hq, hz⟩ := endpoint hx₁ hfx
  obtain ⟨i', hi', q', hq', hz'⟩ := endpoint hx₂ ((hg.bookCell_eq hf h).symm.trans hfx)
  obtain ⟨s₁, s₂⟩ := hR.side i hi i' hi' q q' (hq.trans hq'.symm) (hq ▸ hK₀)
  have apart : ∀ {i : Fin L.size} {q i' q'}, L.tri 0 (L.closing i) q = L.tri 0 (L.closing i₀) q₀ →
      L.tri 0 (L.closing i') q' = L.tri 0 (L.closing i₀) q₀ →
      g (L.tri L.flips i q, 1) ≠ g (L.tri 0 (L.closing i') q', 0) := fun {i q i' q'} e e' => by
    have hμ : μ (L.tri L.flips i q) = L.tri 0 (L.closing i₀) q₀ := (L.tri_closing i q).trans e
    rw [e', ← hμ]
    refine hsplit _ (not_not.1 fun hn => ?_) (hμ.symm ▸ hK₀)
    exact hmap hn (hμ.symm ▸ hy he₀)
  rcases hz with ⟨r, c⟩ | ⟨r, c⟩ <;> rcases hz' with ⟨r', c'⟩ | ⟨r', c'⟩
  · exact hR.equiv.trans r (hR.equiv.trans s₁ (hR.equiv.symm r'))
  · exact absurd (c'.symm.trans (h.symm.trans c)) (apart hq' hq)
  · exact absurd (c.symm.trans (h.trans c')) (apart hq hq')
  · exact hR.equiv.trans r (hR.equiv.trans s₂ (hR.equiv.symm r'))

include hR in
/-- The linked pairs of points of two faces form a closed set. -/
theorem isClosed_rel_face (c d : Fin L.flips × Fin 4) :
    IsClosed {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
      Rel (facePoint c r.1) (facePoint d r.2)} :=
  IsClosed.preimage
    (((stdSimplex.continuous_map c.2.succAbove).comp continuous_fst).prodMk
      ((stdSimplex.continuous_map d.2.succAbove).comp continuous_snd)) (hR.closed c.1 d.1)

variable (hfan : ∀ i i' q q', L.tri 0 i q = L.tri 0 i' q' → L.tri 0 i q ∉ U →
    EqvGen L.NearLink (i, q) (i', q'))

include hR hgl hmap hsplit hfan in
/-- On the binding the triangles of the first stage at one point are linked. -/
theorem rel_fan {i i' : Fin L.size} {q q' : stdSimplex ℝ (Fin 3)}
    (h : L.tri 0 i q = L.tri 0 i' q') (hp : L.tri 0 i q ∉ U) :
    Rel (facePoint (sideFace L 0 i) q) (facePoint (sideFace L 0 i') q') := by
  suffices key : ∀ a b : Fin L.size × stdSimplex ℝ (Fin 3), EqvGen L.NearLink a b →
      Rel (facePoint (sideFace L 0 a.1) a.2) (facePoint (sideFace L 0 b.1) b.2) from
    key _ _ (hfan i i' q q' h hp)
  intro a b e
  induction e with
  | rel a b hab =>
    have hsub : {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
        L.tri 0 a.1 r.1 = L.tri 0 b.1 r.2 ∧ L.tri 0 a.1 r.1 ∈ U} ⊆
        {r | Rel (facePoint (sideFace L 0 a.1) r.1) (facePoint (sideFace L 0 b.1) r.2)} := by
      intro r hr
      have c := (cellMap_sideFace (hf := hf) (hg := hg) a.1 r.1).1
      have c' := (cellMap_sideFace (hf := hf) (hg := hg) b.1 r.2).1
      exact hR.rel_of_mem hgl hmap hsplit (x := facePoint (sideFace L 0 a.1) r.1)
        (x' := facePoint (sideFace L 0 b.1) r.2)
        (c.trans ((congrArg (fun y => g (y, 0)) hr.1).trans c'.symm)) hr.2 c
    have hab' : (a.2, b.2) ∈ closure {r : stdSimplex ℝ (Fin 3) × stdSimplex ℝ (Fin 3) |
        L.tri 0 a.1 r.1 = L.tri 0 b.1 r.2 ∧ L.tri 0 a.1 r.1 ∈ U} := hab
    have hmem := closure_minimal hsub
      (hR.isClosed_rel_face (sideFace L 0 a.1) (sideFace L 0 b.1)) hab'
    exact hmem
  | refl a => exact hR.equiv.refl _
  | symm a b _ ih => exact hR.equiv.symm ih
  | trans a b c _ _ ih ih' => exact hR.equiv.trans ih ih'

include hR in
/-- On the binding every stage is linked to the first. -/
theorem exists_rel_zero {p : Y} (hp : p ∉ U) {k : ℕ} (hk : k ≤ L.flips) :
    ∀ i q, L.tri k i q = p → ∃ i' q', L.tri 0 i' q' = p ∧
      Rel (facePoint (sideFace L k i) q) (facePoint (sideFace L 0 i') q') := by
  induction k with
  | zero => exact fun i q h => ⟨i, q, h, hR.equiv.refl _⟩
  | succ k ih =>
    intro i q h
    let l : Fin L.flips := ⟨k, hk⟩
    by_cases hK : L.Keeps l i
    · obtain ⟨i', q', e, r⟩ := ih (Nat.le_of_succ_le hk) i q
        (((DFunLike.congr_fun (L.tri_succ l i hK).1 q).symm).trans h)
      exact ⟨i', q', e, hR.equiv.trans (hR.equiv.symm (hR.keeps l hK q)) r⟩
    obtain ⟨b, rfl⟩ := not_forall_not.1 hK
    have hq : L.quad l (proj (L.order l) (L.ratios l)
        (stdSimplex.map (upperFace (L.order l) b).succAbove q)) = p :=
            (L.tri_upper l b q).symm.trans h
    have hlow : lowWeight (L.order l) (L.ratios l)
        (stdSimplex.map (upperFace (L.order l) b).succAbove q) = 0 := by
      have := not_lt.1 fun hx => L.notMem_quad hp l ⟨_, (proj_mem_innerSquare _ _ _).2 hx, hq⟩
      linarith [lowWeight_nonneg (L.order l) (L.ratios l)
        (stdSimplex.map (upperFace (L.order l) b).succAbove q),
        highWeight_nonneg (L.order l) (L.ratios l)
        (stdSimplex.map (upperFace (L.order l) b).succAbove q)]
    obtain ⟨b', q', hq'⟩ := exists_lowerFace (L.order l) (L.ratios l) _ hlow
    obtain ⟨i'', q'', e, r⟩ := ih (Nat.le_of_succ_le hk) (L.pair l b') q'
      (((L.tri_lower l b' q').trans (by rw [hq'])).trans hq)
    have hu := hR.atSide (k := k + 1) hk (a := sideFace L (k + 1) (L.pair l b))
      (b := (l, upperFace (L.order l) b)) (Or.inl (atStage_sideFace L _ _))
      (by have := atSide_stageOf L S (l, upperFace (L.order l) b)
          rwa [L.stageOf_upperFace] at this) q
    have hl := hR.atSide (k := k) (Nat.le_of_succ_le hk) (a := (l, lowerFace (L.order l) b'))
      (b := sideFace L k (L.pair l b')) (by
        have := atSide_stageOf L S (l, lowerFace (L.order l) b')
        rwa [L.stageOf_lowerFace] at this) (Or.inl (atStage_sideFace L _ _)) q'
    refine ⟨i'', q'', e, hR.equiv.trans hu (hR.equiv.trans ?_ r)⟩
    have same : facePoint (l, upperFace (L.order l) b) q =
        facePoint (l, lowerFace (L.order l) b') q' := Prod.ext rfl hq'.symm
    rw [same]
    exact hl

variable (hcover : ∀ p ∉ U, ∃ i q, L.tri 0 i q = p)
  (hbind : ∀ p ∉ U, ∀ (p' : Y) (t t' : Icc (0 : ℝ) 1), g (p, t) = g (p', t') →
    EqvGen (fun a b => a ∉ U ∧ μ a = b ∧ b ∉ K) p p')

include hR hgl hmap hsplit hfan hcover in
/-- A run of the monodromy outside the region is linked. -/
theorem rel_run {p p' : Y} (h : EqvGen (fun a b => a ∉ U ∧ μ a = b ∧ b ∉ K) p p') :
    (p ∈ U ↔ p' ∈ U) ∧ (p ∉ U → ∀ i i' q q', L.tri 0 i q = p → L.tri 0 i' q' = p' →
      Rel (facePoint (sideFace L 0 i) q) (facePoint (sideFace L 0 i') q')) := by
  induction h with
  | rel a b hab =>
    obtain ⟨ha, rfl, hb⟩ := hab
    refine ⟨iff_of_false ha (hmap ha), fun _ i i' q q' e e' => ?_⟩
    have climb : ∀ k ≤ L.flips, ∃ j r, L.tri k j r = a := by
      intro k hk
      induction k with
      | zero => exact ⟨i, q, e⟩
      | succ k ih =>
        obtain ⟨j, r, ej⟩ := ih (Nat.le_of_succ_le hk)
        obtain ⟨j', r', ej'⟩ := L.exists_up ⟨k, hk⟩ j r (ej.symm ▸ L.notMem_quad ha _)
        exact ⟨j', r', ej'.trans ej⟩
    obtain ⟨j, r, ej⟩ := climb _ le_rfl
    have hμ : L.tri 0 (L.closing j) r = μ a := by rw [← L.tri_closing, ej]
    obtain ⟨i₁, q₁, e₁, r₁⟩ := hR.exists_rel_zero ha le_rfl j r ej
    refine hR.equiv.trans (hR.equiv.trans (hR.rel_fan hgl hmap hsplit hfan (e.trans e₁.symm)
      (e.symm ▸ ha)) (hR.equiv.symm r₁)) (hR.equiv.trans ?_
      (hR.rel_fan hgl hmap hsplit hfan (hμ.trans e'.symm) (hμ.symm ▸ hmap ha)))
    by_cases hj : j ∈ S
    · exact hR.edge j hj r (hμ.symm ▸ hb)
    · refine hR.atSide (k := 0) (Nat.zero_le _) (i := L.closing j) ?_
        (Or.inl (atStage_sideFace L 0 (L.closing j))) r
      refine Or.inr (Or.inr ⟨fun l h => absurd h (Nat.not_lt_zero _), ?_, ?_⟩) <;>
        rw [L.closing.symm_apply_apply]
      exacts [hj, atStage_sideFace L L.flips j]
  | refl a =>
    exact ⟨Iff.rfl, fun ha i i' q q' e e' =>
      hR.rel_fan hgl hmap hsplit hfan (e.trans e'.symm) (e ▸ ha)⟩
  | symm a b _ ih =>
    exact ⟨ih.1.symm, fun hb i i' q q' e e' =>
      hR.equiv.symm (ih.2 (mt ih.1.1 hb) i' i q' q e' e)⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun ha i i' q q' e e' => ?_⟩
    obtain ⟨j, r, ej⟩ := hcover b (mt ih.1.2 ha)
    exact hR.equiv.trans (ih.2 ha i j q r e ej) (ih'.2 (mt ih.1.2 ha) j i' r q' ej e')

include hR hgl hmap hsplit hfan hcover hbind in
/-- **Points with one image are linked.** -/
theorem rel_of_eq {x x' : Fin L.flips × stdSimplex ℝ (Fin 4)}
    (h : hg.cellMap hf x.1 x.2 = hg.cellMap hf x'.1 x'.2) : Rel x x' := by
  by_cases hp : L.quad x.1 (proj (L.order x.1) (L.ratios x.1) x.2) ∈ U
  · exact hR.rel_of_mem hgl hmap hsplit h hp rfl
  by_cases hp' : L.quad x'.1 (proj (L.order x'.1) (L.ratios x'.1) x'.2) ∈ U
  · exact hR.equiv.symm (hR.rel_of_mem hgl hmap hsplit h.symm hp' rfl)
  have down : ∀ (z : Fin L.flips × stdSimplex ℝ (Fin 4)),
      L.quad z.1 (proj (L.order z.1) (L.ratios z.1) z.2) ∉ U → ∃ i q,
        L.tri 0 i q = L.quad z.1 (proj (L.order z.1) (L.ratios z.1) z.2) ∧
        Rel z (facePoint (sideFace L 0 i) q) := by
    rintro ⟨j, y⟩ hz
    have hlow : lowWeight (L.order j) (L.ratios j) y = 0 := by
      have := not_lt.1 fun hx => L.notMem_quad hz j ⟨_, (proj_mem_innerSquare _ _ _).2 hx, rfl⟩
      linarith [lowWeight_nonneg (L.order j) (L.ratios j) y,
        highWeight_nonneg (L.order j) (L.ratios j) y]
    obtain ⟨b, q, rfl⟩ := exists_lowerFace (L.order j) (L.ratios j) y hlow
    obtain ⟨i, q', e, r⟩ := hR.exists_rel_zero hz j.isLt.le (L.pair j b) q (L.tri_lower j b q)
    refine ⟨i, q', e, hR.equiv.trans ?_ r⟩
    exact hR.atSide (k := (j : ℕ)) j.isLt.le (a := (j, lowerFace (L.order j) b)) (by
      have := atSide_stageOf L S (j, lowerFace (L.order j) b)
      rwa [L.stageOf_lowerFace] at this) (Or.inl (atStage_sideFace L _ _)) q
  obtain ⟨i, q, e, r⟩ := down x hp
  obtain ⟨i', q', e', r'⟩ := down x' hp'
  exact hR.equiv.trans r (hR.equiv.trans ((hR.rel_run hgl hmap hsplit hfan hcover
    (hbind _ hp _ _ _ h)).2 hp i i' q q' e e') (hR.equiv.symm r'))

end IsSeamLink

end FieldTheoryResults.CutBook

end
