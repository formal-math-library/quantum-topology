/-
The value of maps of pieces on a height with a cut into the three classes.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Follow
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.TwoClasses

/-!
# The value of a height cut into the three classes

Maps of the classes of pieces give a map for every height which is cut into pieces of the three
classes in increasing order: the composite.  It does not depend on the cuts, is natural, and is
unchanged along paths of ordered heights, whose levels are followed by isotopies.

## Main definitions

* `FloerAnalysis.PieceMaps.highProp`, `high`: the two higher classes;
* `FloerAnalysis.PieceMaps.valueProp`, `value`: all three.

## Main results

* `FloerAnalysis.PieceMaps.value_eq`, `value_eq'`: the value along any cut;
* `FloerAnalysis.PieceMaps.value_eq_of_isReparamIso`: diffeomorphic heights;
* `FloerAnalysis.PieceMaps.value_eq_of_path`: paths of ordered heights.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace FloerAnalysis.PieceMaps

open Piece

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)] (D : PieceMaps R M)
  {X X' X'' Y Z : BasedThreeManifold}

/-- The composite along a cut between classes is that of any such cut. -/
theorem classComp_eq_of_classCut {s t : Set ℕ} {p q : PieceProp}
    {a b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X'} (hst : IsClassPair s t)
    (ha : D.IsLowerFamily s p a) (hb : D.IsUpperFamily t q b) {P : Piece X X''}
    {A : Piece X X'} {B : Piece X' X''} {v : ℝ} (h : P.IsClassCut A B s t v) (hA : p A)
    (hB : q B) : classComp s t p q a b P = (b B).comp (a A) := by
  have := D.classComp_eq hst ha hb (IsReparamIso.refl P) ⟨_, A, B, v, h, hA, hB⟩ h hA hB
  rwa [D.push_id _ fun _ => rfl, D.push_id _ fun _ => rfl, LinearMap.id_comp,
    LinearMap.comp_id] at this

/-- A part of the lower class below a piece cut between a class and higher ones is absorbed. -/
theorem classComp_cut {k : Fin 3} {t : Set ℕ} {q : PieceProp}
    {b : ∀ {X X' : BasedThreeManifold}, Piece X X' → M X →ₗ[R] M X'}
    (hst : IsClassPair (block k) t) (hb : D.IsUpperFamily t q b) {P : Piece X X''}
    {S : Piece X X'} {B : Piece X' X''} {v : ℝ} (hP : P.IsHeight) (hc : P.IsCut S B v)
    (hS : S.HasIndices (block k)) (hBh : B.IsHeight)
    (hB : classProp (block k) t (fun P => P.HasIndices (block k)) q B) :
    classProp (block k) t (fun P => P.HasIndices (block k)) q P ∧
      classComp (block k) t (fun P => P.HasIndices (block k)) q (fun P => D.map k P) b P =
        (classComp (block k) t (fun P => P.HasIndices (block k)) q (fun P => D.map k P) b B).comp
          (D.map k S) := by
  obtain ⟨Z, A, H, u, hcut, hA, hH⟩ := hB
  obtain ⟨j₁, j₂, hj⟩ := isCut_iff.1 hc
  obtain ⟨k₁, k₂, hk⟩ := isCut_iff.1 hcut.2.1
  obtain ⟨E, l, w, m₁, m₂, hE, hPE, hEc⟩ :=
    hj.exists_assoc_right hP hS.1 hBh hA.1 hcut.2.2.2.1 hk
  have hEk : E.HasIndices (block k) := (isCut_iff.2 ⟨_, _, hEc⟩).hasIndices hE hS hA
  have hPc : P.IsClassCut E H (block k) t _ := ⟨hP, isCut_iff.2 ⟨_, _, hPE⟩, hEk, hcut.2.2.2⟩
  refine ⟨⟨_, E, H, _, hPc, hEk, hH⟩, ?_⟩
  rw [D.classComp_eq_of_classCut hst (D.isLowerFamily_map k) hb hPc hEk hH,
    D.classComp_eq_of_classCut hst (D.isLowerFamily_map k) hb hcut hA hH,
    D.map_cut k E S A w hEk hS hA (isCut_iff.2 ⟨_, _, hEc⟩), LinearMap.comp_assoc]

/-- Being cut into pieces of the two higher classes. -/
def highProp : PieceProp := fun P =>
  classProp (block 1) (block 2) (fun P => P.HasIndices (block 1))
    (fun P => P.HasIndices (block 2)) P

/-- The composite of the maps of the two higher classes. -/
def high (P : Piece X X') : M X →ₗ[R] M X' :=
  classComp (block 1) (block 2) (fun P => P.HasIndices (block 1))
    (fun P => P.HasIndices (block 2)) (fun P => D.map 1 P) (fun P => D.map 2 P) P

/-- The two higher classes form a pair. -/
theorem isClassPair_one_two : IsClassPair (block 1) (block 2) :=
  isClassPair_block (by decide)

/-- The lowest class and the two higher ones form a pair. -/
theorem isClassPair_zero : IsClassPair (block 0) ({2, 3, 4} : Set ℕ) :=
  .inl ⟨subset_rfl, subset_rfl⟩

/-- The two higher classes together are an upper family. -/
theorem isUpperFamily_high : D.IsUpperFamily {2, 3, 4} highProp fun P => D.high P where
  hasIndices P hP := by
    obtain ⟨Z, A, B, v, hc, hA, hB⟩ := hP
    exact hc.2.1.hasIndices hc.1 (hA.mono (by simp [block]))
      (hB.mono (by simp [block, insert_subset_iff]))
  natural := D.isNatural_classComp isClassPair_one_two (D.isLowerFamily_map 1)
    (D.isUpperFamily_map 2)
  absorb P S B v hP hc hS hB := by
    obtain ⟨Z, A, H, u, hcut, hA, hH⟩ := id hB
    obtain ⟨h₁, h₂⟩ := D.classComp_cut isClassPair_one_two (D.isUpperFamily_map 2) hP.1 hc
      (hS.mono (empty_subset _)) hcut.1 hB
    refine ⟨h₁, h₂.trans ?_⟩
    rw [D.map_of_noCritical 1 0 S hS]
    rfl

/-- Being cut into pieces of the three classes. -/
def valueProp : PieceProp := fun P =>
  classProp (block 0) {2, 3, 4} (fun P => P.HasIndices (block 0)) highProp P

/-- The composite of the maps of the three classes. -/
def value (P : Piece X X') : M X →ₗ[R] M X' :=
  classComp (block 0) {2, 3, 4} (fun P => P.HasIndices (block 0)) highProp
    (fun P => D.map 0 P) (fun P => D.high P) P

/-- **The value along any cut into the three classes.** -/
theorem value_eq {P : Piece X X''} {L : Piece X Y} {B : Piece Y X''} {N : Piece Y Z}
    {H : Piece Z X''} {v w : ℝ} (hP : P.IsHeight) (hc : P.IsCut L B v) (hB : B.IsHeight)
    (hc' : B.IsCut N H w) (hL : L.HasIndices (block 0)) (hN : N.HasIndices (block 1))
    (hH : H.HasIndices (block 2)) :
    valueProp P ∧ D.value P = ((D.map 2 H).comp (D.map 1 N)).comp (D.map 0 L) := by
  have hBc : B.IsClassCut N H (block 1) (block 2) w := ⟨hB, hc', hN, hH⟩
  have hBp : highProp B := ⟨Z, N, H, w, hBc, hN, hH⟩
  have hPc : P.IsClassCut L B (block 0) {2, 3, 4} v :=
    ⟨hP, hc, hL, D.isUpperFamily_high.hasIndices B hBp⟩
  refine ⟨⟨Y, L, B, v, hPc, hL, hBp⟩, ?_⟩
  have e : D.high B = (D.map 2 H).comp (D.map 1 N) :=
    D.classComp_eq_of_classCut isClassPair_one_two (D.isLowerFamily_map 1)
      (D.isUpperFamily_map 2) hBc hN hH
  rw [value, D.classComp_eq_of_classCut isClassPair_zero (D.isLowerFamily_map 0)
    D.isUpperFamily_high hPc hL hBp, e]

/-- The value when the lower two classes are cut off first. -/
theorem value_eq' {P : Piece X X''} {Q : Piece X Z} {L : Piece X Y} {N : Piece Y Z}
    {H : Piece Z X''} {v w : ℝ} (hP : P.IsHeight) (hc : P.IsCut Q H v) (hQ : Q.IsHeight)
    (hc' : Q.IsCut L N w) (hL : L.HasIndices (block 0)) (hN : N.HasIndices (block 1))
    (hH : H.HasIndices (block 2)) :
    valueProp P ∧ D.value P = (D.map 2 H).comp ((D.map 1 N).comp (D.map 0 L)) := by
  obtain ⟨j₁, j₂, hj⟩ := isCut_iff.1 hc
  obtain ⟨k₁, k₂, hk⟩ := isCut_iff.1 hc'
  obtain ⟨E, l, b, m₁, m₂, hE, hPE, hEc⟩ := hj.exists_assoc_left hP hQ hH.1 hL.1 hN.1 hk
  obtain ⟨h₁, h₂⟩ := D.value_eq hP (isCut_iff.2 ⟨_, _, hPE⟩) hE (isCut_iff.2 ⟨_, _, hEc⟩) hL hN hH
  exact ⟨h₁, h₂.trans (LinearMap.comp_assoc _ _ _)⟩

/-- An ordered height has a value. -/
theorem valueProp_of_isOrdered {P : Piece X X'} (h : P.IsOrdered) : valueProp P := by
  obtain ⟨Y, Z, L, B, N, H, j₁, j₂, k₁, k₂, w, hc, hB, hc', -, -, hL, hN, hH⟩ :=
    h.exists_isCut_three
  have hBc : B.IsClassCut N H (block 1) (block 2) w := ⟨hB, isCut_iff.2 ⟨_, _, hc'⟩, hN, hH⟩
  exact ⟨Y, L, B, 1 / 3, ⟨h.1, isCut_iff.2 ⟨_, _, hc⟩, hL,
    hBc.2.1.hasIndices hB (hN.mono (by simp [block]))
      (hH.mono (by simp [block, insert_subset_iff]))⟩, hL, ⟨Z, N, H, w, hBc, hN, hH⟩⟩

/-- Diffeomorphic heights over the identities have one value. -/
theorem value_eq_of_isReparamIso {P P' : Piece X X'} {d : BasedDiffeomorphism X X}
    {d' : BasedDiffeomorphism X' X'} (hi : P.IsReparamIso P' d d') (hd : ∀ x, d x = x)
    (hd' : ∀ y, d' y = y) (hP : valueProp P) (hP' : valueProp P') : D.value P = D.value P' := by
  have := D.isNatural_classComp isClassPair_zero (D.isLowerFamily_map 0) D.isUpperFamily_high
    P P' d d' hi hP hP'
  rwa [D.push_id d hd, D.push_id d' hd', LinearMap.id_comp, LinearMap.comp_id] at this

/-- **Paths of ordered heights do not change the value.** -/
theorem value_eq_of_path {W : BasedCobordism X X'} {G : ℝ → W.bordism.carrier → ℝ}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry G))
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsOrdered ⟨W, G t⟩) :
    D.value ⟨W, G 0⟩ = D.value ⟨W, G 1⟩ := by
  obtain ⟨ψ, hψ⟩ := exists_isFollowing_of_isOrdered hG ho
  have h0 := ho 0 (left_mem_Icc.2 zero_le_one)
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨Y, Z, L, B, N, H, j₁, j₂, k₁, k₂, w, hc, hB, hc', -, hw, hL, hN, hH⟩ :=
    h0.exists_isCut_three
  obtain ⟨φ₁, hφ₁, hφ₁d, hf₁⟩ := hc.left.reparam
  obtain ⟨φ₂, hφ₂, hφ₂d, hf₂⟩ := hc.right.reparam
  obtain ⟨θ₁, hθ₁, hθ₁d, hg₁⟩ := hc'.left.reparam
  obtain ⟨θ₂, hθ₂, hθ₂d, hg₂⟩ := hc'.right.reparam
  -- the values at the ends of the parts
  have p₁ : φ₁ 0 = 0 := by
    have e := hf₁ (L.cob.bordism.inEnd X.basepoint)
    rwa [hL.1.apply_inEnd, hc.apply_inEnd, h0.1.apply_inEnd, eq_comm] at e
  have p₂ : φ₁ 1 = 1 / 3 := by
    have e := hf₁ (L.cob.bordism.outEnd Y.basepoint)
    rwa [hL.1.apply_outEnd, hc.fn_seam, eq_comm] at e
  have p₃ : φ₂ 0 = 1 / 3 := by
    have e := hf₂ (B.cob.bordism.inEnd Y.basepoint)
    rwa [hB.apply_inEnd, ← hc.seam, hc.fn_seam, eq_comm] at e
  have p₄ : φ₂ 1 = 1 := by
    have e := hf₂ (B.cob.bordism.outEnd X'.basepoint)
    rwa [hB.apply_outEnd, hc.apply_outEnd, h0.1.apply_outEnd, eq_comm] at e
  have q₁ : θ₁ 0 = 0 := by
    have e := hg₁ (N.cob.bordism.inEnd Y.basepoint)
    rwa [hN.1.apply_inEnd, hc'.apply_inEnd, hB.apply_inEnd, eq_comm] at e
  have q₂ : θ₁ 1 = w := by
    have e := hg₁ (N.cob.bordism.outEnd Z.basepoint)
    rwa [hN.1.apply_outEnd, hc'.fn_seam, eq_comm] at e
  have q₃ : θ₂ 0 = w := by
    have e := hg₂ (H.cob.bordism.inEnd Z.basepoint)
    rwa [hH.1.apply_inEnd, ← hc'.seam, hc'.fn_seam, eq_comm] at e
  have q₄ : θ₂ 1 = 1 := by
    have e := hg₂ (H.cob.bordism.outEnd X'.basepoint)
    rwa [hH.1.apply_outEnd, hc'.apply_outEnd, hB.apply_outEnd, eq_comm] at e
  have hm₂ : StrictMono φ₂ := strictMono_of_deriv_pos hφ₂d
  have hsec : φ₂ w = 2 / 3 := by
    have e := (hw (k₁ (N.cob.bordism.outEnd Z.basepoint))).2 (hc'.fn_seam _)
    rwa [hf₂, hc'.fn_seam] at e
  obtain ⟨ψR, hψR, hψRf⟩ :=
    hψ.exists_areHomotopicIn (Q := B) hG (fun t ht => (ho t ht).1)
      (fun t ht _ hx => (ho t ht).not_mem_of_isCriticalPoint hx) hB hc.right.contMDiff
      hc.right.injective_mfderiv (a := 1 / 3) (b := 1) (.inl (by simp)) (.inr rfl)
      (hc.right.range_eq.trans (Set.ext fun x => ⟨fun h => ⟨h, (h0.1.mem_Icc x).2⟩, fun h => h.1⟩))
      hφ₂ hφ₂d p₃ p₄ hf₂ (s := univ) fun _ _ _ _ _ => mem_univ _
  obtain ⟨gL, hgL, hgLf⟩ := exists_areHomotopicIn_low hψ hG ho hL.1 hc.left.contMDiff
    hc.left.injective_mfderiv hφ₁ hφ₁d hf₁ p₁ p₂ hc.left.range_eq
  have hj : ∀ x, φ₂ (θ₁ (N.fn x)) = G 0 (j₂ (k₁ x)) := fun x => by rw [← hg₁, ← hf₂]
  have hj' : ∀ x, φ₂ (θ₂ (H.fn x)) = G 0 (j₂ (k₂ x)) := fun x => by rw [← hg₂, ← hf₂]
  have hder : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ t, 0 < deriv θ t) → ∀ t,
      0 < deriv (φ₂ ∘ θ) t := fun θ hθ hθd t => by
    rw [deriv_comp t (hφ₂.differentiable (by simp) _) (hθ.differentiable (by simp) t)]
    exact mul_pos (hφ₂d _) (hθd t)
  obtain ⟨gN, hgN, hgNf⟩ := exists_areHomotopicIn_middle hψ hG ho hN.1
    (hc.right.contMDiff.comp hc'.left.contMDiff) (hc.right.trans hc'.left).injective_mfderiv
    (hφ₂.comp hθ₁) (hder θ₁ hθ₁ hθ₁d) (fun x => (hj x).symm) (by simp [q₁, p₃])
    (by simp [q₂, hsec]) (by
      rw [range_comp, hc'.left.range_eq]
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hc.right.range_eq.le ⟨y, rfl⟩, (hf₂ y).trans_le (hsec ▸ hm₂.monotone hy)⟩
      · obtain ⟨y, rfl⟩ := hc.right.range_eq.ge hx.1
        exact ⟨y, hm₂.le_iff_le.1 (by rw [← hf₂, hsec]; exact hx.2), rfl⟩)
  obtain ⟨gH, hgH, hgHf⟩ := exists_areHomotopicIn_high hψ hG ho hH.1
    (hc.right.contMDiff.comp hc'.right.contMDiff) (hc.right.trans hc'.right).injective_mfderiv
    (hφ₂.comp hθ₂) (hder θ₂ hθ₂ hθ₂d) (fun x => (hj' x).symm) (by simp [q₃, hsec])
    (by simp [q₄, p₄]) (by
      rw [range_comp, hc'.right.range_eq]
      ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hsec ▸ hm₂.monotone hy).trans (hf₂ y).ge
      · obtain ⟨y, rfl⟩ := hc.right.range_eq.ge (show x ∈ {x | (1 / 3 : ℝ) ≤ G 0 x} from
          (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3).trans hx)
        exact ⟨y, hm₂.le_iff_le.1 (by rw [← hf₂, hsec]; exact hx), rfl⟩)
  -- heights at the end of the homotopies
  have hend : ∀ {U U' : BasedThreeManifold} {V : BasedCobordism U U'} {s : Set ℕ}
      {f g : V.bordism.carrier → ℝ}, AreHomotopicIn V s f g → Piece.HasIndices ⟨V, g⟩ s :=
    fun ⟨K, _, _, hK1, hK⟩ => hK1 ▸ hK 1 h1
  have hG1 : Piece.IsHeight ⟨W, G 1⟩ := (ho 1 h1).1
  have hiso := hψ.isIso 1 (G 1) (d := BasedDiffeomorphism.id X)
    (d' := BasedDiffeomorphism.id X') (fun _ => rfl) fun _ => rfl
  have hP : Piece.IsHeight ⟨W, G 1 ∘ ψ 1⟩ := hiso.isHeight hG1
  have hfol := fun c (hc : c ∈ ({1 / 3, 2 / 3} : Set ℝ)) x => hψ.follows 1 h1 c hc x
  -- the cuts read through the family
  have hcutB : Piece.IsCut ⟨B.cob, ψR⟩ ⟨N.cob, gN⟩ ⟨H.cob, gH⟩ w := isCut_iff.2 ⟨k₁, k₂,
    ⟨hc'.left.contMDiff, hc'.left.injective, hc'.left.injective_mfderiv, hc'.left.preserves, by
      rw [hc'.left.range_eq]
      ext y
      show B.fn y ≤ w ↔ ψR y ≤ w
      rw [← hm₂.le_iff_le, ← hm₂.le_iff_le (a := ψR y), ← hψRf, ← hf₂, hsec]
      exact (hfol (2 / 3) (by simp) _).2.1.symm,
      θ₁, hθ₁, hθ₁d, fun x => hm₂.injective ((hψRf _).symm.trans (hgNf x))⟩,
    ⟨hc'.right.contMDiff, hc'.right.injective, hc'.right.injective_mfderiv, hc'.right.preserves, by
      rw [hc'.right.range_eq]
      ext y
      show w ≤ B.fn y ↔ w ≤ ψR y
      rw [← hm₂.le_iff_le, ← hm₂.le_iff_le (b := ψR y), ← hψRf, ← hf₂, hsec]
      exact (hfol (2 / 3) (by simp) _).2.2.symm,
      θ₂, hθ₂, hθ₂d, fun x => hm₂.injective ((hψRf _).symm.trans (hgHf x))⟩,
    hc'.apply_inEnd, hc'.apply_outEnd, hc'.seam, hc'.homotopic⟩
  have hcut : Piece.IsCut ⟨W, G 1 ∘ ψ 1⟩ ⟨L.cob, gL⟩ ⟨B.cob, ψR⟩ (1 / 3) := isCut_iff.2 ⟨j₁, j₂,
    ⟨hc.left.contMDiff, hc.left.injective, hc.left.injective_mfderiv, hc.left.preserves,
      hc.left.range_eq.trans (Set.ext fun x => (hfol (1 / 3) (by simp) x).2.1.symm),
      φ₁, hφ₁, hφ₁d, hgLf⟩,
    ⟨hc.right.contMDiff, hc.right.injective, hc.right.injective_mfderiv, hc.right.preserves,
      hc.right.range_eq.trans (Set.ext fun x => (hfol (1 / 3) (by simp) x).2.2.symm),
      φ₂, hφ₂, hφ₂d, hψRf⟩,
    hc.apply_inEnd, hc.apply_outEnd, hc.seam, hc.homotopic⟩
  obtain ⟨hp, e⟩ := D.value_eq hP hcut (hend hψR).1 hcutB (hend hgL) (hend hgN) (hend hgH)
  rw [← D.value_eq_of_isReparamIso hiso.isReparamIso (fun _ => rfl) (fun _ => rfl) hp
      (valueProp_of_isOrdered (ho 1 h1)), e,
    ← D.map_homotopy 0 _ _ _ hgL, ← D.map_homotopy 1 _ _ _ hgN, ← D.map_homotopy 2 _ _ _ hgH]
  exact (D.value_eq h0.1 (isCut_iff.2 ⟨_, _, hc⟩) hB (isCut_iff.2 ⟨_, _, hc'⟩) hL hN hH).2

end FloerAnalysis.PieceMaps
