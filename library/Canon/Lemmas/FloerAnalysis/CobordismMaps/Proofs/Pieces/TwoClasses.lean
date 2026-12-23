/-
The composite along a cut between two classes of the index.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.CutExists
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Iso
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.LevelPaths
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.PointPush
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.RegionPaths
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Cuts between two classes

A family of maps on pieces with indices in a lower class and one on pieces with indices in a
higher class, both natural and absorbing pieces without critical points, give a composite along a
cut between the classes which does not depend on the cut and is natural.  Applied to the maps of
two classes and again to one of them and the composite, it makes the value of an ordered height
independent of its cuts.

## Main definitions

* `FloerAnalysis.PieceMaps.IsNatural`, `IsLowerFamily`, `IsUpperFamily`;
* `FloerAnalysis.Piece.IsClassPair`, `IsClassCut`: the cuts between two classes;
* `FloerAnalysis.PieceMaps.classComp`: the composite.

## Main results

* `FloerAnalysis.PieceMaps.comp_eq_of_classCut`: independence of the cut;
* `FloerAnalysis.PieceMaps.isNatural_classComp`: naturality.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis

/-- A property of pieces. -/
abbrev PieceProp := ∀ {X X' : BasedThreeManifold}, Piece X X' → Prop

section Paths

variable {M : Type*} [TopologicalSpace M]

/-- Homotopy of paths only sees their values. -/
private theorem homotopic_congr {a b a' b' : M} {p q : Path a b} {p' q' : Path a' b'}
    (hp : ∀ t, p t = p' t) (hq : ∀ t, q t = q' t) (h : p.Homotopic q) : p'.Homotopic q' := by
  obtain rfl : a = a' := p.source.symm.trans ((hp 0).trans p'.source)
  obtain rfl : b = b' := p.target.symm.trans ((hp 1).trans p'.target)
  rwa [← Path.ext (funext hp), ← Path.ext (funext hq)]

/-- A common first half is cancelled. -/
private theorem homotopic_cancel_left {a b c : M} {u : Path a b} {p q : Path b c}
    (h : (u.trans p).Homotopic (u.trans q)) : p.Homotopic q := by
  have e : ∀ r : Path b c, (u.symm.trans (u.trans r)).Homotopic r := fun r =>
    (Path.Homotopic.trans_assoc _ _ _).symm.trans
      (((Path.Homotopic.symm_trans u).hcomp (Path.Homotopic.refl r)).trans
        (Path.Homotopic.refl_trans r))
  exact (e p).symm.trans (((Path.Homotopic.refl u.symm).hcomp h).trans (e q))

/-- A common second half is cancelled. -/
private theorem homotopic_cancel_right {a b c : M} {u : Path b c} {p q : Path a b}
    (h : (p.trans u).Homotopic (q.trans u)) : p.Homotopic q := by
  have e : ∀ r : Path a b, ((r.trans u).trans u.symm).Homotopic r := fun r =>
    (Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl r).hcomp (Path.Homotopic.trans_symm u)).trans
        (Path.Homotopic.trans_refl r))
  exact (e p).symm.trans ((h.hcomp (Path.Homotopic.refl u.symm)).trans (e q))

end Paths

namespace Piece

/-- A path in a side is the image of one in the piece immersed onto it. -/
theorem IsSideVia.exists_pathLift {X X' Z Z' : BasedThreeManifold} {P : Piece Z Z'} {Q : Piece X X'}
    {j : Q.cob.bordism.carrier → P.cob.bordism.carrier} {S : Set P.cob.bordism.carrier}
    (h : P.IsSideVia Q j S) {p q : Q.cob.bordism.carrier} {p' q' : P.cob.bordism.carrier}
    (γ : Path p' q') (hγ : ∀ t, γ t ∈ S) (hp : j p = p') (hq : j q = q') :
    ∃ α : Path p q, ∀ t, j (α t) = γ t := by
  have hγ' : ∀ t, ∃ w, j w = γ t := fun t => h.range_eq.ge (hγ t)
  choose α hα using hγ'
  exact ⟨{ toFun := α
           continuous_toFun := (h.contMDiff.continuous.isClosedEmbedding
             h.injective).isEmbedding.continuous_iff.2
             (show Continuous (j ∘ α) by
               rw [show j ∘ α = γ from funext hα]
               exact γ.continuous)
           source' := h.injective (by rw [hα, γ.source, hp])
           target' := h.injective (by rw [hα, γ.target, hq]) }, hα⟩

/-- The lower and the upper set of indices of a cut with connected level: they are disjoint and
either the lower ones are at most one and the upper at least two, or the lower at most two and the
upper at least three. -/
def IsClassPair (s t : Set ℕ) : Prop :=
  (s ⊆ {0, 1} ∧ t ⊆ {2, 3, 4}) ∨ (s ⊆ {0, 1, 2} ∧ t ⊆ {3, 4})

/-- The two sets of a class pair are disjoint. -/
theorem IsClassPair.disjoint {s t : Set ℕ} (h : IsClassPair s t) {i : ℕ} (hs : i ∈ s)
    (ht : i ∈ t) : False := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    have := h₁ hs <;> have := h₂ ht <;> simp at * <;> omega

/-- The classes of two different indices form a class pair. -/
theorem isClassPair_block {k l : Fin 3} (hkl : k < l) : IsClassPair (block k) (block l) := by
  fin_cases k <;> fin_cases l <;>
    first
      | exact absurd hkl (by decide)
      | (left; constructor <;> simp [block]; done)
      | (right; constructor <;> simp [block])

/-- A cut of a height into parts with the indices in `s` and in `t`. -/
def IsClassCut {X X' X'' : BasedThreeManifold} (P : Piece X X'') (A : Piece X X')
    (B : Piece X' X'') (s t : Set ℕ) (v : ℝ) : Prop :=
  P.IsHeight ∧ P.IsCut A B v ∧ A.HasIndices s ∧ B.HasIndices t

theorem IsClassCut.mem_Ioo {X X' X'' : BasedThreeManifold} {P : Piece X X''} {A : Piece X X'}
    {B : Piece X' X''} {s t : Set ℕ} {v : ℝ} (h : P.IsClassCut A B s t v) :
    v ∈ Ioo (0 : ℝ) 1 :=
  let ⟨_, _, hj⟩ := isCut_iff.1 h.2.1
  hj.mem_Ioo h.1 h.2.2.1.1 h.2.2.2.1

/-- A cut between two classes can be moved down through values without critical points. -/
theorem IsClassCut.exists_below {X X' X'' : BasedThreeManifold} {P : Piece X X''} {A : Piece X X'}
    {B : Piece X' X''} {s t : Set ℕ} {v u : ℝ} (hst : IsClassPair s t)
    (h : P.IsClassCut A B s t v)
    (h0 : 0 < u) (hu : u < v)
    (hreg : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ∉ Icc u v) :
    ∃ (Y : BasedThreeManifold) (A' : Piece X Y) (S : Piece Y X') (B' : Piece Y X'') (a b : ℝ),
      P.IsClassCut A' B' s t u ∧ A.IsCut A' S a ∧ B'.IsCut S B b ∧ S.HasIndices ∅ := by
  obtain ⟨hP, hc, hA, hB⟩ := h
  obtain ⟨j₁, j₂, hj⟩ := isCut_iff.1 hc
  have hs : ∀ i ∈ s, i ≤ 2 := fun i hi => by
    rcases hst with ⟨hs, -⟩ | ⟨hs, -⟩ <;> have := hs hi <;> simp at this <;> omega
  obtain ⟨Y, A', S, B', a, b, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hj.exists_isCut_below hP hA.1 hB.1 hs hA hB h0 hu hreg
  exact ⟨Y, A', S, B', a, b, ⟨hP, h₁, h₂, h₃⟩, h₄, h₅, h₆⟩

/-- Critical values of a cut between classes avoid the value. -/
theorem IsClassCut.class_of_crit {X X' X'' : BasedThreeManifold} {P : Piece X X''} {A : Piece X X'}
    {B : Piece X' X''} {s t : Set ℕ} {v : ℝ} (h : P.IsClassCut A B s t v)
    {x : P.cob.bordism.carrier} (hx : IsCriticalPoint (𝓡∂ 4) P.fn x) :
    (morseIndexB (𝓡∂ 4) P.fn x ∈ s ∧ P.fn x < v) ∨
      (morseIndexB (𝓡∂ 4) P.fn x ∈ t ∧ v < P.fn x) := by
  obtain ⟨hP, hc, hA, hB⟩ := h
  obtain ⟨j₁, j₂, hj⟩ := isCut_iff.1 hc
  have hreg : ∀ y, P.fn y = v → ¬IsCriticalPoint (𝓡∂ 4) P.fn y := fun y hy =>
    hj.not_isCriticalPoint hA.1 hy
  rcases lt_trichotomy (P.fn x) v with hlt | heq | hgt
  · obtain ⟨w, rfl⟩ := hj.left.range_eq.ge hlt.le
    obtain ⟨hw, hi⟩ := hj.isCriticalPoint_left hP hreg hA.1 w
    exact .inl ⟨(hi (hw.2 hx)).2 ▸ hA.2 w (hw.2 hx), hlt⟩
  · exact absurd hx (hreg x heq)
  · obtain ⟨w, rfl⟩ := hj.right.range_eq.ge hgt.le
    obtain ⟨hw, hi⟩ := hj.isCriticalPoint_right hP hreg hB.1 w
    exact .inr ⟨(hi (hw.2 hx)).2 ▸ hB.2 w (hw.2 hx), hgt⟩

end Piece

namespace PieceMaps

open Piece

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M)
  {s t : Set ℕ} {p q : PieceProp}
  {a b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X'}
  {X X' X'' Y Y' Y'' : BasedThreeManifold}

/-- A family of maps of pieces with the property `p` is natural. -/
def IsNatural (p : PieceProp)
    (a : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X') : Prop :=
  ∀ {X X' Y Y' : BasedThreeManifold} (P : Piece X X') (P' : Piece Y Y')
    (d : BasedDiffeomorphism X Y) (d' : BasedDiffeomorphism X' Y'),
    P.IsReparamIso P' d d' → p P → p P' → (D.push d').comp (a P) = (a P').comp (D.push d)

/-- A natural family on pieces with indices in `s` and the property `p`, which absorbs pieces
without critical points from above. -/
structure IsLowerFamily (s : Set ℕ) (p : PieceProp)
    (a : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X') : Prop where
  /-- The indices of the pieces. -/
  hasIndices {X X' : BasedThreeManifold} (P : Piece X X') : p P → P.HasIndices s
  /-- It is natural. -/
  natural : D.IsNatural p a
  /-- The lower part of such a piece has the property and its map is the one of the piece followed
  by that of the upper part, if this has no critical point. -/
  absorb {X X' X'' : BasedThreeManifold} (P : Piece X X'') (A : Piece X X') (S : Piece X' X'')
    (v : ℝ) : p P → P.IsCut A S v → A.HasIndices s → S.HasIndices ∅ →
      p A ∧ a P = (D.map 0 S).comp (a A)

/-- A natural family on pieces with indices in `t` and the property `q`, which absorbs pieces
without critical points from below. -/
structure IsUpperFamily (t : Set ℕ) (q : PieceProp)
    (b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X') : Prop where
  /-- The indices of the pieces. -/
  hasIndices {X X' : BasedThreeManifold} (P : Piece X X') : q P → P.HasIndices t
  /-- It is natural. -/
  natural : D.IsNatural q b
  /-- A piece with such an upper part over one without critical points has the property, and its
  map is that of the lower part followed by that of the upper. -/
  absorb {X X' X'' : BasedThreeManifold} (P : Piece X X'') (S : Piece X X') (B : Piece X' X'')
    (v : ℝ) : P.HasIndices t → P.IsCut S B v → S.HasIndices ∅ → q B →
      q P ∧ b P = (b B).comp (D.map 0 S)

/-- The maps of a class form a lower family. -/
theorem isLowerFamily_map (k : Fin 3) :
    D.IsLowerFamily (block k) (fun P => P.HasIndices (block k)) fun P => D.map k P where
  hasIndices _ h := h
  natural _ _ _ _ hi hP _ := D.map_reparamIso k hi hP
  absorb P A S v hP hc hA hS := ⟨hA, by
    rw [D.map_cut k P A S v hP hA (hS.mono (empty_subset _)) hc, D.map_of_noCritical k 0 S hS]⟩

/-- The maps of a class form an upper family. -/
theorem isUpperFamily_map (k : Fin 3) :
    D.IsUpperFamily (block k) (fun P => P.HasIndices (block k)) fun P => D.map k P where
  hasIndices _ h := h
  natural _ _ _ _ hi hP _ := D.map_reparamIso k hi hP
  absorb P S B v hP hc hS hB := ⟨hP, by
    rw [D.map_cut k P S B v hP (hS.mono (empty_subset _)) hB hc, D.map_of_noCritical k 0 S hS]⟩

theorem comp_eq_of_level (hst : IsClassPair s t) (ha : D.IsNatural p a) (hb : D.IsNatural q b)
    {P : Piece X X''} {P' : Piece Y Y''} {d : BasedDiffeomorphism X Y}
    {d'' : BasedDiffeomorphism X'' Y''} {φ : ℝ → ℝ} {v : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hiso : IsIso ⟨P.cob, φ ∘ P.fn⟩ P' d d'')
    {A : Piece X X'} {B : Piece X' X''} {A' : Piece Y Y'} {B' : Piece Y' Y''}
    (h : P.IsClassCut A B s t v) (h' : P'.IsClassCut A' B' s t (φ v))
    (hA : p A) (hB : q B) (hA' : p A') (hB' : q B') :
    (D.push d'').comp ((b B).comp (a A)) = ((b B').comp (a A')).comp (D.push d) := by
  obtain ⟨hP, hc, hAs, hBt⟩ := h
  obtain ⟨hP', hc', hAs', hBt'⟩ := h'
  obtain ⟨j₁, j₂, hj⟩ := isCut_iff.1 hc
  obtain ⟨k₁, k₂, hk⟩ := isCut_iff.1 hc'
  obtain ⟨ψ, hψ, hψi, hψo, hψf, hψa⟩ := hiso
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  let o' := A'.cob.bordism
  let u' := B'.cob.bordism
  let F : C(o'.carrier, P'.cob.bordism.carrier) := ⟨k₁, hk.left.contMDiff.continuous⟩
  let G : C(u'.carrier, P'.cob.bordism.carrier) := ⟨k₂, hk.right.contMDiff.continuous⟩
  -- the image of the middle base point
  obtain ⟨z, hz⟩ : ∃ z, k₁ (o'.outEnd z) = ψ (j₁ (A.cob.bordism.outEnd X'.basepoint)) :=
    (hk.range_seam hAs'.1).ge ((hψf _).trans (congrArg φ (hj.fn_seam _)))
  -- the images of the half arcs
  obtain ⟨α, hα⟩ := hk.left.exists_pathLift (p := o'.inEnd Y.basepoint) (q := o'.outEnd z)
    (A.cob.arc.map (ψ.continuous.comp hj.left.contMDiff.continuous))
    (fun t => (hψf _).trans_le (hm.monotone (hj.left.range_eq.le ⟨_, rfl⟩)))
    (by rw [hk.apply_inEnd, comp_apply, hj.apply_inEnd, hψi, d.map_basepoint]) hz
  obtain ⟨β, hβ⟩ := hk.right.exists_pathLift (p := u'.inEnd z) (q := u'.outEnd Y''.basepoint)
    (B.cob.arc.map (ψ.continuous.comp hj.right.contMDiff.continuous))
    (fun t => (hm.monotone (hj.right.range_eq.le ⟨_, rfl⟩)).trans (hψf _).ge)
    (by rw [← hk.seam, comp_apply, ← hj.seam, hz])
    (by rw [hk.apply_outEnd, comp_apply, hj.apply_outEnd, hψo, d''.map_basepoint])
  let u : Path (P'.cob.bordism.inEnd Y.basepoint) (k₁ (o'.outEnd z)) :=
    (α.map F.continuous).cast (hk.apply_inEnd _).symm rfl
  let w : Path (k₁ (o'.outEnd z)) (P'.cob.bordism.outEnd Y''.basepoint) :=
    (β.map G.continuous).cast (hk.seam z) (hk.apply_outEnd _).symm
  have huw : (u.trans w).Homotopic P'.cob.arc := by
    obtain ⟨a₀, b₀, ha₀, hb₀, hab⟩ := hj.homotopic
    have e : (u.trans w).toContinuousMap = (⟨ψ, ψ.continuous⟩ :
        C(P.cob.bordism.carrier, P'.cob.bordism.carrier)).comp
          (a₀.trans b₀).toContinuousMap := by
      ext r
      show u.trans w r = ψ (a₀.trans b₀ r)
      simp only [Path.trans_apply]
      split_ifs
      · show k₁ (α _) = _
        rw [hα, ha₀]
        rfl
      · show k₂ (β _) = _
        rw [hβ, hb₀]
        rfl
    have hh := (ContinuousMap.HomotopicRel.comp_continuousMap hab
      (⟨ψ, ψ.continuous⟩ : C(P.cob.bordism.carrier, P'.cob.bordism.carrier))).trans hψa
    rw [← e] at hh
    exact hh
  let Z : BasedThreeManifold := { Y' with basepoint := z }
  let A₀ : Piece Y Z := ⟨⟨o', α⟩, A'.fn⟩
  let B₀ : Piece Z Y'' := ⟨⟨u', β⟩, B'.fn⟩
  have hA₀h : A₀.IsHeight :=
    ⟨hAs'.1.1, hAs'.1.2, hAs'.1.3, hAs'.1.4, hAs'.1.5, hAs'.1.6⟩
  have hB₀h : B₀.IsHeight :=
    ⟨hBt'.1.1, hBt'.1.2, hBt'.1.3, hBt'.1.4, hBt'.1.5, hBt'.1.6⟩
  have hk₀ : P'.IsCutVia A₀ B₀ (φ v) k₁ k₂ :=
    ⟨⟨hk.left.1, hk.left.2, hk.left.3, hk.left.4, hk.left.5, hk.left.6⟩,
      ⟨hk.right.1, hk.right.2, hk.right.3, hk.right.4, hk.right.5, hk.right.6⟩,
      hk.apply_inEnd, hk.apply_outEnd, hk.seam, u, w, fun _ => rfl, fun _ => rfl, huw⟩
  obtain ⟨e, heA, heB⟩ :=
    hj.exists_isReparamIso (A' := A₀) (B' := B₀) (d := d) (d' := d'') hφ hd
    hk₀ hAs.1 hBt.1 hA₀h hB₀h ψ hψ hψi hψo hψf hz.symm
    ⟨(ContinuousMap.HomotopyRel.refl _ _).cast rfl (ContinuousMap.ext fun r => (hα r).symm),
      fun p => (hψf _).trans_le (hm.monotone (hj.left.range_eq.le ⟨_, rfl⟩))⟩
    ⟨(ContinuousMap.HomotopyRel.refl _ _).cast rfl (ContinuousMap.ext fun r => (hβ r).symm),
      fun p => (hm.monotone (hj.right.range_eq.le ⟨_, rfl⟩)).trans (hψf _).ge⟩
  -- the path in the level
  let a' := A'.cob.arc
  let b' := B'.cob.arc
  obtain ⟨σ, hσA, hσB⟩ : ∃ σ : Path z Y'.basepoint,
      (α.trans (σ.map o'.outEnd.continuous)).Homotopic a' ∧
        β.Homotopic ((σ.map u'.inEnd.continuous).trans b') := by
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁⟩ := hk.homotopic
    have hreg : ∀ x, IsCriticalPoint (𝓡∂ 4) P'.fn x → P'.fn x ≠ φ v :=
      fun x hx he => hk.not_isCriticalPoint hAs'.1 he hx
    have hvI : φ v ∈ Ioo (0 : ℝ) 1 := hk.mem_Ioo hP' hAs'.1 hBt'.1
    have hclass : ∀ x, IsCriticalPoint (𝓡∂ 4) P'.fn x → _ :=
      fun x hx => IsClassCut.class_of_crit ⟨hP', hc', hAs', hBt'⟩ hx
    have hrr : (u.trans w).Homotopic (a₁.trans b₁) := huw.trans hab₁.symm
    -- the path `σ` seen in the two sides
    have hL : ∀ σ : Path z Y'.basepoint,
        (α.trans (σ.map o'.outEnd.continuous)).Homotopic a' →
        (u.trans ((σ.map o'.outEnd.continuous).map F.continuous)).Homotopic a₁ := fun σ hσ ↦ by
      refine homotopic_congr (p := (α.trans (σ.map o'.outEnd.continuous)).map F.continuous)
        (q := a'.map F.continuous) (fun r => ?_) (fun r => (ha₁ r).symm) (hσ.map F)
      rw [Path.map_trans]
      simp only [Path.trans_apply]
      rfl
    have hR : ∀ σ : Path z Y'.basepoint,
        β.Homotopic ((σ.map u'.inEnd.continuous).trans b') →
        w.Homotopic (((σ.map o'.outEnd.continuous).map F.continuous).trans b₁) := fun σ hσ ↦ by
      refine homotopic_congr (p := β.map G.continuous)
        (q := ((σ.map u'.inEnd.continuous).trans b').map G.continuous) (fun r => rfl)
        (fun r => ?_) (hσ.map G)
      rw [Path.map_trans]
      simp only [Path.trans_apply]
      split_ifs
      · exact (hk.seam _).symm
      · exact (hb₁ _).symm
    rcases hst with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · obtain ⟨σ, hσ⟩ := (hAs'.mono (t := {0, 1, 2}) fun i hi => by
        have := hs hi; simp at this ⊢; omega).exists_homotopic_outEnd (α.symm.trans a')
      have hσA : (α.trans (σ.map o'.outEnd.continuous)).Homotopic a' :=
        ((Path.Homotopic.refl α).hcomp hσ).trans
          ((Path.Homotopic.trans_assoc _ _ _).symm.trans
            (((Path.Homotopic.trans_symm α).hcomp (Path.Homotopic.refl a')).trans
              (Path.Homotopic.refl_trans a')))
      refine ⟨σ, hσA, hP'.homotopic_of_upper (B := B') G.continuous hk.right.injective
        hk.right.range_eq hvI hreg (fun x hx hlt => ?_) _ _ ?_⟩
      · rcases hclass x hx with ⟨h1, -⟩ | ⟨-, h2⟩
        · have := hs h1; simp at this; omega
        · exact absurd h2 hlt.not_gt
      · have hw : w.Homotopic (((σ.map o'.outEnd.continuous).map F.continuous).trans b₁) :=
          homotopic_cancel_left (hrr.trans ((((hL σ hσA).symm).hcomp
            (Path.Homotopic.refl b₁)).trans (Path.Homotopic.trans_assoc _ _ _)))
        refine homotopic_congr (p := w)
          (q := ((σ.map o'.outEnd.continuous).map F.continuous).trans b₁)
          (fun r => rfl) (fun r => ?_) hw
        rw [Path.map_trans]
        simp only [Path.trans_apply]
        split_ifs
        · exact hk.seam _
        · exact hb₁ _
    · obtain ⟨σ, hσ⟩ := (hBt'.mono (t := {2, 3, 4}) fun i hi => by
        have := ht hi; simp at this ⊢; omega).exists_homotopic_inEnd (β.trans b'.symm)
      have hσB : β.Homotopic ((σ.map u'.inEnd.continuous).trans b') :=
        ((hσ.hcomp (Path.Homotopic.refl b')).trans
          ((Path.Homotopic.trans_assoc _ _ _).trans
            (((Path.Homotopic.refl β).hcomp (Path.Homotopic.symm_trans b')).trans
              (Path.Homotopic.trans_refl β)))).symm
      refine ⟨σ, hP'.homotopic_of_lower (B := A') F.continuous hk.left.injective
        hk.left.range_eq hvI hreg (fun x hx hlt => ?_) _ _ ?_, hσB⟩
      · rcases hclass x hx with ⟨-, h2⟩ | ⟨h1, -⟩
        · exact absurd h2 hlt.not_gt
        · have := ht h1; simp at this; omega
      · have hu : (u.trans ((σ.map o'.outEnd.continuous).map F.continuous)).Homotopic a₁ :=
          homotopic_cancel_right ((Path.Homotopic.trans_assoc _ _ _).trans
            ((((Path.Homotopic.refl u).hcomp (hR σ hσB).symm)).trans hrr))
        refine homotopic_congr (fun r => ?_) (fun r => ha₁ r) hu
        rw [Path.map_trans]
        simp only [Path.trans_apply]
        rfl
  -- the push along the path
  obtain ⟨d₀, hl, hr⟩ := exists_pointPush (X := Z) (z := Y'.basepoint) σ
  have hiA : A₀.IsIso A' (BasedDiffeomorphism.id Y) d₀ := hl A₀ hA₀h a' hσA.symm
  have hiB : B₀.IsIso B' d₀ (BasedDiffeomorphism.id Y'') := hr B₀ hB₀h b'
    ((((Path.Homotopic.refl (σ.map u'.inEnd.continuous).symm).hcomp hσB).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.trans
        (((Path.Homotopic.symm_trans _).hcomp (Path.Homotopic.refl b')).trans
          (Path.Homotopic.refl_trans b')))).symm)
  have iA := heA.trans_isIso hiA
  have iB := heB.trans_isIso hiB
  rw [BasedDiffeomorphism.id_comp] at iA iB
  have nA := ha A A' d (d₀.comp e) iA hA hA'
  have nB := hb B B' (d₀.comp e) d'' iB hB hB'
  rw [← LinearMap.comp_assoc, nB, LinearMap.comp_assoc, nA, LinearMap.comp_assoc]

variable (hst : IsClassPair s t) (ha : D.IsLowerFamily s p a) (hb : D.IsUpperFamily t q b)
include hst ha hb

/-- Moving a cut down through values without critical points. -/
theorem exists_comp_eq_below {P : Piece X X''} {A : Piece X X'} {B : Piece X' X''}
    {v u : ℝ} (h : P.IsClassCut A B s t v) (hA : p A) (hB : q B) (h0 : 0 < u) (hu : u < v)
    (hreg : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ∉ Icc u v) :
    ∃ (Z : BasedThreeManifold) (A' : Piece X Z) (B' : Piece Z X''),
      P.IsClassCut A' B' s t u ∧ p A' ∧ q B' ∧ (b B).comp (a A) = (b B').comp (a A') := by
  obtain ⟨Z, A', S, B', c, c', hA', hAS, hSB, hS⟩ := h.exists_below hst h0 hu hreg
  obtain ⟨hpA, ea⟩ := ha.absorb A A' S c hA hAS hA'.2.2.1 hS
  obtain ⟨hqB, eb⟩ := hb.absorb B' S B c' hA'.2.2.2 hSB hS hB
  exact ⟨Z, A', B', hA', hpA, hqB, by rw [ea, eb, LinearMap.comp_assoc]⟩

/-- **The composite along a cut between two classes is natural and independent of the cut.** -/
theorem comp_eq_of_classCut {P : Piece X X''} {P' : Piece Y Y''}
    {d : BasedDiffeomorphism X Y} {d'' : BasedDiffeomorphism X'' Y''}
    (hiso : P.IsReparamIso P' d d'') {A : Piece X X'} {B : Piece X' X''} {A' : Piece Y Y'}
    {B' : Piece Y' Y''} {v v' : ℝ} (h : P.IsClassCut A B s t v)
    (h' : P'.IsClassCut A' B' s t v') (hA : p A) (hB : q B) (hA' : p A') (hB' : q B') :
    (D.push d'').comp ((b B).comp (a A)) = ((b B').comp (a A')).comp (D.push d) := by
  obtain ⟨φ, hφ, hd, hφ0, hφ1, hi⟩ := hiso
  have key : ∀ {V V' : BasedThreeManifold} {A : Piece X V} {B : Piece V X''} {A' : Piece Y V'}
      {B' : Piece V' Y''} {v : ℝ}, P.IsClassCut A B s t v → P'.IsClassCut A' B' s t (φ v) →
      p A → q B → p A' → q B' →
      (D.push d'').comp ((b B).comp (a A)) = ((b B').comp (a A')).comp (D.push d) :=
    fun h h' => D.comp_eq_of_level hst ha.natural hb.natural hφ hd hi h h'
  obtain ⟨ψ, hψo, hψi, hψe, hψf, hψa⟩ := hi
  -- critical points correspond
  have hcrit : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x →
      IsCriticalPoint (𝓡∂ 4) P'.fn (ψ x) ∧
        morseIndexB (𝓡∂ 4) P'.fn (ψ x) = morseIndexB (𝓡∂ 4) P.fn x := by
    intro x hx
    have e : P'.fn ∘ ψ = φ ∘ P.fn := funext hψf
    have hc := (h.1.isCriticalPoint_reparam_iff hφ hd x).2 hx
    rw [← e] at hc
    have hc' := (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (ψ.isLocalDiffeomorph x)
      ((h'.1.contMDiff _).mdifferentiableAt (by simp))).1 hc
    refine ⟨hc', ?_⟩
    rw [← h.1.morseIndexB_reparam hφ hd hx, ← e]
    exact (morseIndex_comp_of_isLocalDiffeomorphAt (ψ.isLocalDiffeomorph x) (h'.1.contMDiff _) hc'
      (h.1.isInteriorPoint x hx) (h'.1.isInteriorPoint _ hc')).symm
  have hm : StrictMono φ := strictMono_of_deriv_pos hd
  -- the classes on the two sides
  have hside : ∀ x, IsCriticalPoint (𝓡∂ 4) P.fn x →
      (P.fn x < v ∧ φ (P.fn x) < v') ∨ (v < P.fn x ∧ v' < φ (P.fn x)) := by
    intro x hx
    obtain ⟨hc', hidx⟩ := hcrit x hx
    have e : P'.fn (ψ x) = φ (P.fn x) := hψf x
    rcases h.class_of_crit hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases h'.class_of_crit hc' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rw [hidx] at h3 <;> rw [e] at h4
    exacts [.inl ⟨h2, h4⟩, (hst.disjoint h1 h3).elim, (hst.disjoint h3 h1).elim,
      .inr ⟨h2, h4⟩]
  rcases lt_trichotomy (φ v) v' with hlt | heq | hgt
  · obtain ⟨Z, A₁, B₁, h₁, hpA₁, hqB₁, e₁⟩ :=
      D.exists_comp_eq_below hst ha hb h' hA' hB'
      (hφ0 ▸ hm h.mem_Ioo.1) hlt fun y hy hmem => by
        obtain ⟨x, rfl⟩ : ∃ x, ψ x = y := ψ.surjective y
        have hx : IsCriticalPoint (𝓡∂ 4) P.fn x := by
          have e : P'.fn ∘ ψ = φ ∘ P.fn := funext hψf
          refine (h.1.isCriticalPoint_reparam_iff hφ hd x).1 ?_
          rw [← e]
          exact (isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (ψ.isLocalDiffeomorph x)
            ((h'.1.contMDiff _).mdifferentiableAt (by simp))).2 hy
        rw [show P'.fn (ψ x) = φ (P.fn x) from hψf x] at hmem
        rcases hside x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (hm h1).not_ge hmem.1
        · exact h2.not_ge hmem.2
    rw [e₁]
    exact key h h₁ hA hB hpA₁ hqB₁
  · exact key h (heq ▸ h') hA hB hA' hB'
  · obtain ⟨u, hu, hue⟩ : ∃ u ∈ Ioo 0 v, φ u = v' :=
      intermediate_value_Ioo h.mem_Ioo.1.le hφ.continuous.continuousOn
        ⟨hφ0.symm ▸ h'.mem_Ioo.1, hgt⟩
    obtain ⟨Z, A₁, B₁, h₁, hpA₁, hqB₁, e₁⟩ :=
      D.exists_comp_eq_below hst ha hb h hA hB hu.1 hu.2 fun x hx hmem => by
      rcases hside x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ((hm.monotone hmem.1).trans_lt h2).ne hue
      · exact h1.not_ge hmem.2
    rw [e₁]
    exact key h₁ (hue.symm ▸ h') hpA₁ hqB₁ hA' hB'

omit hst ha hb

/-- The property of having a cut between the classes. -/
def classProp (s t : Set ℕ) (p q : PieceProp) : PieceProp := fun {X X''} P =>
  ∃ (V : BasedThreeManifold) (A : Piece X V) (B : Piece V X'') (v : ℝ),
    P.IsClassCut A B s t v ∧ p A ∧ q B

open scoped Classical in
/-- The composite along some cut between the classes. -/
def classComp (s t : Set ℕ) (p q : PieceProp)
    (a b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X')
    (P : Piece X X'') : M X →ₗ[R] M X'' :=
  if h : classProp s t p q P then
    (b h.choose_spec.choose_spec.choose).comp (a h.choose_spec.choose)
  else 0

include hst ha hb

/-- The composite is that along any cut. -/
theorem classComp_eq {P : Piece X X''} {P' : Piece Y Y''} {d : BasedDiffeomorphism X Y}
    {d'' : BasedDiffeomorphism X'' Y''} (hiso : P.IsReparamIso P' d d'') {A' : Piece Y Y'}
    {B' : Piece Y' Y''} {v' : ℝ} (hP : classProp s t p q P) (h' : P'.IsClassCut A' B' s t v')
    (hA' : p A') (hB' : q B') :
    (D.push d'').comp (classComp s t p q a b P) = ((b B').comp (a A')).comp (D.push d) := by
  rw [classComp, dif_pos hP]
  obtain ⟨h, hA, hB⟩ := hP.choose_spec.choose_spec.choose_spec.choose_spec
  exact D.comp_eq_of_classCut hst ha hb hiso h h' hA hB hA' hB'

/-- The composites are natural. -/
theorem isNatural_classComp : D.IsNatural (classProp s t p q) (classComp s t p q a b) := by
  intro X X' Y Y' P P' d d' hiso hP hP'
  simp only [show classComp s t p q a b P' = _ from dif_pos hP']
  obtain ⟨h, hA, hB⟩ := hP'.choose_spec.choose_spec.choose_spec.choose_spec
  exact D.classComp_eq hst ha hb hiso hP h hA hB

end PieceMaps

end FloerAnalysis
