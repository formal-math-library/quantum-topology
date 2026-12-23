/-
The pieces of a composite cobordism are exchanged into the three classes.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Mathlib.Data.List.Basic

/-!
# The composite of two ordered pieces

Two ordered pieces without extrema, one after the other, fall into six pure parts.  The handles
of the second of index one move left past those of index three and two of the first, then those
of index two past those of index three; the parts of one class merge.  A decomposition is kept as
the list of its indices with the composite of the maps, so that an exchange of neighbours does
not see how the cuts are nested.

The calculus of cuts, re-association and replacement of the function of a part, enters as the
hypotheses `CutRules`.

## Main results

* `FloerAnalysis.Realises`: the decompositions with their maps.
* `FloerAnalysis.Realises.exchange`: an exchange of neighbours.
* `FloerAnalysis.Realises.exists_composite`: the composite as an ordered piece.
-/

open scoped Manifold
open Set Manifold

noncomputable section

namespace FloerAnalysis

open Piece

/-- What is used of cuts: they re-associate; the function of a part can be put in place of the
old one, changing only the piece next to the seam within the classes of its indices; a piece has
the indices of its parts; a piece in three classes becomes ordered by reparametrisation. -/
structure CutRules : Prop where
  /-- A cut of the first part gives a cut of the piece at the same level. -/
  assoc_left {X Y Z X' : BasedThreeManifold} (P : Piece X X') (A : Piece X Z) (B : Piece Z X')
    (C : Piece X Y) (D : Piece Y Z) (v u : ℝ) :
    P.IsHeight → A.IsHeight → B.IsHeight → C.IsHeight → D.IsHeight →
      P.IsCut A B v → A.IsCut C D u →
        ∃ (E : Piece Y X') (v' u' : ℝ), E.IsHeight ∧ P.IsCut C E v' ∧ E.IsCut D B u'
  /-- A cut of the second part gives a cut of the piece at the same level. -/
  assoc_right {X Y Z X' : BasedThreeManifold} (P : Piece X X') (A : Piece X Y) (B : Piece Y X')
    (C : Piece Y Z) (D : Piece Z X') (v u : ℝ) :
    P.IsHeight → A.IsHeight → B.IsHeight → C.IsHeight → D.IsHeight →
      P.IsCut A B v → B.IsCut C D u →
        ∃ (E : Piece X Z) (v' u' : ℝ), E.IsHeight ∧ P.IsCut E D v' ∧ E.IsCut A C u'
  /-- A new function on the first part is put in place of the old one. -/
  replace_left {X Y Z X' : BasedThreeManifold} (P : Piece X X') (A : Piece X Z) (B : Piece Z X')
    (g : A.cob.bordism.carrier → ℝ) (C : Piece X Y) (D : Piece Y Z) (v u : ℝ) :
    P.IsHeight → A.IsHeight → B.IsHeight → P.IsCut A B v →
      Piece.IsHeight ⟨A.cob, g⟩ → C.IsHeight → D.IsHeight → Piece.IsCut ⟨A.cob, g⟩ C D u →
        ∃ (g' : P.cob.bordism.carrier → ℝ) (g₁ : A.cob.bordism.carrier → ℝ)
          (d : D.cob.bordism.carrier → ℝ) (v' u' : ℝ),
          Piece.IsHeight ⟨P.cob, g'⟩ ∧ Piece.IsHeight ⟨A.cob, g₁⟩ ∧
          Piece.IsCut ⟨P.cob, g'⟩ ⟨A.cob, g₁⟩ B v' ∧
          Piece.IsCut ⟨A.cob, g₁⟩ C ⟨D.cob, d⟩ u' ∧
          ∀ s, D.HasIndices s → AreHomotopicIn D.cob s D.fn d
  /-- A new function on the second part is put in place of the old one. -/
  replace_right {X Y Z X' : BasedThreeManifold} (P : Piece X X') (A : Piece X Y) (B : Piece Y X')
    (g : B.cob.bordism.carrier → ℝ) (C : Piece Y Z) (D : Piece Z X') (v u : ℝ) :
    P.IsHeight → A.IsHeight → B.IsHeight → P.IsCut A B v →
      Piece.IsHeight ⟨B.cob, g⟩ → C.IsHeight → D.IsHeight → Piece.IsCut ⟨B.cob, g⟩ C D u →
        ∃ (g' : P.cob.bordism.carrier → ℝ) (g₁ : B.cob.bordism.carrier → ℝ)
          (c : C.cob.bordism.carrier → ℝ) (v' u' : ℝ),
          Piece.IsHeight ⟨P.cob, g'⟩ ∧ Piece.IsHeight ⟨B.cob, g₁⟩ ∧
          Piece.IsCut ⟨P.cob, g'⟩ A ⟨B.cob, g₁⟩ v' ∧
          Piece.IsCut ⟨B.cob, g₁⟩ ⟨C.cob, c⟩ D u' ∧
          ∀ s, C.HasIndices s → AreHomotopicIn C.cob s C.fn c
  /-- The indices of a piece are those of its parts. -/
  hasIndices {X Y X' : BasedThreeManifold} (P : Piece X X') (A : Piece X Y) (B : Piece Y X')
    (v : ℝ) (s : Set ℕ) :
    P.IsHeight → P.IsCut A B v → A.HasIndices s → B.HasIndices s → P.HasIndices s
  /-- A reparametrisation orders a piece cut into the three classes. -/
  exists_isOrdered {X Y Z X' : BasedThreeManifold} (P : Piece X X') (Q : Piece X Z)
    (H : Piece Z X') (L : Piece X Y) (N : Piece Y Z) (v u : ℝ) :
    P.IsHeight → Q.IsHeight → P.IsCut Q H v → Q.IsCut L N u →
      L.HasIndices {1} → N.HasIndices {2} → H.HasIndices {3} →
        ∃ g : P.cob.bordism.carrier → ℝ,
          Piece.IsOrdered ⟨P.cob, g⟩ ∧ Piece.IsCut ⟨P.cob, g⟩ Q H (2 / 3)

variable {R : Type*} [Semiring R] {M : BasedThreeManifold → Type*}
  [∀ X, AddCommMonoid (M X)] [∀ X, Module R (M X)]

/-- `Realises D P l φ` says that repeated cuts split `P` into pure pieces of the classes `l`, in
this order, and that `φ` is the composite of their maps. -/
inductive Realises (D : PieceMaps R M) : {X X' : BasedThreeManifold} → Piece X X' →
    List (Fin 3) → (M X →ₗ[R] M X') → Prop
  | pure {X X' : BasedThreeManifold} {P : Piece X X'} (k : Fin 3)
      (hP : P.HasIndices {(k : ℕ) + 1}) : Realises D P [k] (D.map k P)
  | cut {X Y X' : BasedThreeManifold} {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'} {v : ℝ}
      {l l' : List (Fin 3)} {φ : M X →ₗ[R] M Y} {ψ : M Y →ₗ[R] M X'}
      (hP : P.IsHeight) (h : P.IsCut A B v) (hA : Realises D A l φ) (hB : Realises D B l' ψ) :
      Realises D P (l ++ l') (ψ.comp φ)

/-- The index of a class other than an extremum belongs to the class. -/
theorem singleton_subset_block (k : Fin 3) : {(k : ℕ) + 1} ⊆ block k := by
  fin_cases k <;> simp [block]

namespace Realises

variable {D : PieceMaps R M} {X X' : BasedThreeManifold} {P : Piece X X'} {l : List (Fin 3)}
  {φ : M X →ₗ[R] M X'}

theorem isHeight (h : Realises D P l φ) : P.IsHeight := by
  cases h with
  | pure k hP => exact hP.1
  | cut hP _ _ _ => exact hP

theorem ne_nil (h : Realises D P l φ) : l ≠ [] := by
  induction h with
  | pure => simp
  | cut _ _ _ _ ihA _ => simp [ihA]

/-- A decomposition in one class only has one piece. -/
theorem eq_map_of_replicate (hR : CutRules) (h : Realises D P l φ) {k : Fin 3}
    (hl : ∀ j ∈ l, j = k) : P.HasIndices {(k : ℕ) + 1} ∧ φ = D.map k P := by
  induction h with
  | pure j hP =>
    obtain rfl := hl j (List.mem_singleton_self j)
    exact ⟨hP, rfl⟩
  | cut hP hc _ _ ihA ihB =>
    obtain ⟨hA, rfl⟩ := ihA fun j hj => hl j (List.mem_append_left _ hj)
    obtain ⟨hB, rfl⟩ := ihB fun j hj => hl j (List.mem_append_right _ hj)
    have hPk := hR.hasIndices _ _ _ _ _ hP hc hA hB
    have hsub := singleton_subset_block k
    exact ⟨hPk, (D.map_cut k _ _ _ _ ⟨hPk.1, fun x hx => hsub (hPk.2 x hx)⟩
      ⟨hA.1, fun x hx => hsub (hA.2 x hx)⟩ ⟨hB.1, fun x hx => hsub (hB.2 x hx)⟩ hc).symm⟩

/-- A decomposition can be cut between any two neighbours. -/
theorem exists_split (hR : CutRules) (h : Realises D P l φ) :
    ∀ {l₁ l₂ : List (Fin 3)}, l = l₁ ++ l₂ → l₁ ≠ [] → l₂ ≠ [] →
      ∃ (Y : BasedThreeManifold) (A : Piece X Y) (B : Piece Y X') (v : ℝ)
        (φ₁ : M X →ₗ[R] M Y) (φ₂ : M Y →ₗ[R] M X'),
        P.IsCut A B v ∧ Realises D A l₁ φ₁ ∧ Realises D B l₂ φ₂ ∧ φ = φ₂.comp φ₁ := by
  induction h with
  | pure k hP =>
    intro l₁ l₂ hl h₁ h₂
    have hlen := congrArg List.length hl
    have := List.length_pos_iff.2 h₁
    have := List.length_pos_iff.2 h₂
    simp at hlen
    omega
  | @cut X Y X' P A B v la lb φA φB hP hc hA hB ihA ihB =>
    intro l₁ l₂ hl h₁ h₂
    obtain ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ := List.append_eq_append_iff.1 hl
    · by_cases ht : t = []
      · subst ht
        exact ⟨Y, A, B, v, φA, φB, hc, by simpa using hA, by simpa using hB, rfl⟩
      · obtain ⟨Z, C, E, u, ψ₁, ψ₂, hc', hC, hE, rfl⟩ := ihB rfl ht h₂
        obtain ⟨F, v', u', hF, h1, h2⟩ := hR.assoc_right P A B C E v u hP hA.isHeight
          hB.isHeight hC.isHeight hE.isHeight hc hc'
        exact ⟨Z, F, E, v', ψ₁.comp φA, ψ₂, h1, .cut hF h2 hA hC, hE,
          LinearMap.comp_assoc _ _ _⟩
    · by_cases ht : t = []
      · subst ht
        exact ⟨Y, A, B, v, φA, φB, hc, by simpa using hA, by simpa using hB, rfl⟩
      · obtain ⟨Z, C, E, u, ψ₁, ψ₂, hc', hC, hE, rfl⟩ := ihA rfl h₁ ht
        obtain ⟨F, v', u', hF, h1, h2⟩ := hR.assoc_left P A B C E v u hP hA.isHeight
          hB.isHeight hC.isHeight hE.isHeight hc hc'
        exact ⟨Z, C, F, v', ψ₁, φB.comp ψ₂, h1, hC, .cut hF h2 hE hB,
          (LinearMap.comp_assoc _ _ _).symm⟩

/-- A homotopic function on a pure piece keeps the decomposition. -/
theorem of_areHomotopicIn {k : Fin 3} {d : P.cob.bordism.carrier → ℝ}
    (h : ∀ s, P.HasIndices s → AreHomotopicIn P.cob s P.fn d) (hP : Realises D P [k] φ) :
    Realises D ⟨P.cob, d⟩ [k] φ := by
  generalize hl : [k] = m at hP
  cases hP with
  | pure j hj =>
    obtain rfl : k = j := by simpa using hl
    obtain ⟨H, hH, h0, h1, hind⟩ := h _ hj
    have hd : Piece.HasIndices ⟨P.cob, d⟩ {(k : ℕ) + 1} := h1 ▸ hind 1 (right_mem_Icc.2 zero_le_one)
    have hmap : D.map k ⟨P.cob, d⟩ = D.map k P := (D.map_homotopy k P.cob P.fn d
      ⟨H, hH, h0, h1, fun t ht => ⟨(hind t ht).1, fun x hx =>
        singleton_subset_block k ((hind t ht).2 x hx)⟩⟩).symm
    exact hmap ▸ .pure k hd
  | cut _ _ hA hB =>
    have hlen := congrArg List.length hl
    have := List.length_pos_iff.2 hA.ne_nil
    have := List.length_pos_iff.2 hB.ne_nil
    simp at hlen
    omega

/-- A decomposition of a new function on the first part passes to the piece. -/
theorem replace_left (hR : CutRules) {Y : BasedThreeManifold} {A : Piece X Y} {B : Piece Y X'}
    {v : ℝ} (hP : P.IsHeight) (hA : A.IsHeight) (hc : P.IsCut A B v)
    {g : A.cob.bordism.carrier → ℝ} {l' : List (Fin 3)} {φ₁ : M X →ₗ[R] M Y}
    {φ₂ : M Y →ₗ[R] M X'} (hg : Realises D ⟨A.cob, g⟩ l φ₁) (hl : 2 ≤ l.length)
    (hB : Realises D B l' φ₂) :
    ∃ g', Realises D ⟨P.cob, g'⟩ (l ++ l') (φ₂.comp φ₁) := by
  obtain ⟨l₀, k, rfl⟩ := (List.eq_nil_or_concat l).resolve_left hg.ne_nil
  simp only [List.concat_eq_append] at hg hl ⊢
  obtain ⟨Z, C, E, u, ψ₁, ψ₂, hgc, hC, hE, rfl⟩ := hg.exists_split hR rfl
    (by rintro rfl; simp at hl) (by simp)
  obtain ⟨g', g₁, d, v', u', hg', hg₁, h1, h2, hd⟩ := hR.replace_left P A B g C E v u hP hA
    hB.isHeight hc hg.isHeight hC.isHeight hE.isHeight hgc
  exact ⟨g', .cut hg' h1 (.cut hg₁ h2 hC (hE.of_areHomotopicIn hd)) hB⟩

/-- A decomposition of a new function on the second part passes to the piece. -/
theorem replace_right (hR : CutRules) {Y : BasedThreeManifold} {A : Piece X Y} {B : Piece Y X'}
    {v : ℝ} (hP : P.IsHeight) (hB : B.IsHeight) (hc : P.IsCut A B v)
    {g : B.cob.bordism.carrier → ℝ} {l' : List (Fin 3)} {φ₁ : M X →ₗ[R] M Y}
    {φ₂ : M Y →ₗ[R] M X'} (hA : Realises D A l' φ₁) (hg : Realises D ⟨B.cob, g⟩ l φ₂)
    (hl : 2 ≤ l.length) :
    ∃ g', Realises D ⟨P.cob, g'⟩ (l' ++ l) (φ₂.comp φ₁) := by
  obtain ⟨k, l₀, rfl⟩ := List.exists_cons_of_ne_nil hg.ne_nil
  obtain ⟨Z, C, E, u, ψ₁, ψ₂, hgc, hC, hE, rfl⟩ := hg.exists_split hR
    (l₁ := [k]) (l₂ := l₀) rfl (by simp) (by rintro rfl; simp at hl)
  obtain ⟨g', g₁, c, v', u', hg', hg₁, h1, h2, hd⟩ := hR.replace_right P A B g C E v u hP
    hA.isHeight hB hc hg.isHeight hC.isHeight hE.isHeight hgc
  exact ⟨g', .cut hg' h1 hA (.cut hg₁ h2 (hC.of_areHomotopicIn hd) hE)⟩

/-- Two pure neighbours in the wrong order are exchanged. -/
theorem exchange_pair {i j : Fin 3} (hji : j < i) (hR : CutRules)
    (h : Realises D P [i, j] φ) : ∃ g, Realises D ⟨P.cob, g⟩ [j, i] φ := by
  obtain ⟨Y, A, B, v, φ₁, φ₂, hc, hA, hB, rfl⟩ := h.exists_split hR
    (l₁ := [i]) (l₂ := [j]) rfl (by simp) (by simp)
  obtain ⟨hAi, rfl⟩ := hA.eq_map_of_replicate hR (k := i) (by simp)
  obtain ⟨hBj, rfl⟩ := hB.eq_map_of_replicate hR (k := j) (by simp)
  obtain ⟨g, Z, A', B', v', hg, hc', hA', hB', he⟩ :=
    D.exists_swap i j P A B v hji h.isHeight hc hAi hBj
  exact ⟨g, he ▸ Realises.cut hg hc' (.pure j hA') (.pure i hB')⟩

/-- **Exchange of neighbours** in a decomposition. -/
theorem exchange {i j : Fin 3} (hji : j < i) (hR : CutRules) {l₁ l₂ : List (Fin 3)}
    (h : Realises D P (l₁ ++ i :: j :: l₂) φ) :
    ∃ g, Realises D ⟨P.cob, g⟩ (l₁ ++ j :: i :: l₂) φ := by
  have front : ∀ {X : BasedThreeManifold} {P : Piece X X'} {φ : M X →ₗ[R] M X'},
      Realises D P (i :: j :: l₂) φ → ∃ g, Realises D ⟨P.cob, g⟩ (j :: i :: l₂) φ := by
    intro X P φ h
    by_cases h₂ : l₂ = []
    · subst h₂; exact h.exchange_pair hji hR
    obtain ⟨Y, A, B, v, φ₁, φ₂, hc, hA, hB, rfl⟩ := h.exists_split hR
      (l₁ := [i, j]) (l₂ := l₂) rfl (by simp) h₂
    obtain ⟨g, hg⟩ := hA.exchange_pair hji hR
    exact replace_left hR h.isHeight hA.isHeight hc hg (by simp) hB
  by_cases h₁ : l₁ = []
  · subst h₁; exact front h
  obtain ⟨Y, A, B, v, φ₁, φ₂, hc, hA, hB, rfl⟩ := h.exists_split hR
    (l₁ := l₁) (l₂ := i :: j :: l₂) rfl h₁ (by simp)
  obtain ⟨g, hg⟩ := front hB
  exact replace_right hR h.isHeight hB.isHeight hc hA hg (by simp)

end Realises

/-- **The composite of two ordered pieces is an ordered piece.**  If `P` is cut into `A` and `B`,
each cut into pure pieces of index one, two and three, then an ordered function on the cobordism
of `P` has such pieces with the same composite of the maps. -/
theorem Realises.exists_composite (D : PieceMaps R M) (hR : CutRules)
    {X Y X' YA ZA YB ZB : BasedThreeManifold} {P : Piece X X'} {A : Piece X Y} {B : Piece Y X'}
    {A₁ : Piece X ZA} {H : Piece ZA Y} {L : Piece X YA} {N : Piece YA ZA}
    {B₁ : Piece Y ZB} {H' : Piece ZB X'} {L' : Piece Y YB} {N' : Piece YB ZB}
    {v u w u' w' : ℝ}
    (hP : P.IsHeight) (hc : P.IsCut A B v)
    (hA : A.IsHeight) (hA₁ : A₁.IsHeight) (hcA : A.IsCut A₁ H u) (hcA₁ : A₁.IsCut L N w)
    (hL : L.HasIndices {1}) (hN : N.HasIndices {2}) (hH : H.HasIndices {3})
    (hB : B.IsHeight) (hB₁ : B₁.IsHeight) (hcB : B.IsCut B₁ H' u') (hcB₁ : B₁.IsCut L' N' w')
    (hL' : L'.HasIndices {1}) (hN' : N'.HasIndices {2}) (hH' : H'.HasIndices {3}) :
    ∃ (g : P.cob.bordism.carrier → ℝ) (Y' Z' : BasedThreeManifold) (Q : Piece X Z')
      (H₀ : Piece Z' X') (L₀ : Piece X Y') (N₀ : Piece Y' Z') (w₀ : ℝ),
      Piece.IsOrdered ⟨P.cob, g⟩ ∧ Q.IsHeight ∧ Piece.IsCut ⟨P.cob, g⟩ Q H₀ (2 / 3) ∧
      Q.IsCut L₀ N₀ w₀ ∧ L₀.HasIndices {1} ∧ N₀.HasIndices {2} ∧ H₀.HasIndices {3} ∧
      (D.map 2 H₀).comp ((D.map 1 N₀).comp (D.map 0 L₀)) =
        ((D.map 2 H').comp ((D.map 1 N').comp (D.map 0 L'))).comp
          ((D.map 2 H).comp ((D.map 1 N).comp (D.map 0 L))) := by
  have hwA : Realises D A ([0, 1] ++ [2]) ((D.map 2 H).comp ((D.map 1 N).comp (D.map 0 L))) :=
    .cut hA hcA (.cut hA₁ hcA₁ (.pure 0 hL) (.pure 1 hN)) (.pure 2 hH)
  have hwB : Realises D B ([0, 1] ++ [2])
      ((D.map 2 H').comp ((D.map 1 N').comp (D.map 0 L'))) :=
    .cut hB hcB (.cut hB₁ hcB₁ (.pure 0 hL') (.pure 1 hN')) (.pure 2 hH')
  have h₀ := Realises.cut hP hc hwA hwB
  obtain ⟨g₁, h₁⟩ := Realises.exchange (i := 2) (j := 0) (by decide) hR
    (l₁ := [0, 1]) (l₂ := [1, 2]) h₀
  obtain ⟨g₂, h₂⟩ := Realises.exchange (i := 1) (j := 0) (by decide) hR
    (l₁ := [0]) (l₂ := [2, 1, 2]) h₁
  obtain ⟨g₃, h₃⟩ := Realises.exchange (i := 2) (j := 1) (by decide) hR
    (l₁ := [0, 0, 1]) (l₂ := [2]) h₂
  obtain ⟨Z', Q, H₀, v₀, φQ, φH, hcQ, hwQ, hwH, he⟩ := h₃.exists_split hR
    (l₁ := [0, 0, 1, 1]) (l₂ := [2, 2]) rfl (by simp) (by simp)
  obtain ⟨Y', L₀, N₀, w₀, φL, φN, hcL, hwL, hwN, rfl⟩ := hwQ.exists_split hR
    (l₁ := [0, 0]) (l₂ := [1, 1]) rfl (by simp) (by simp)
  obtain ⟨hL₀, rfl⟩ := hwL.eq_map_of_replicate hR (k := 0) (by simp)
  obtain ⟨hN₀, rfl⟩ := hwN.eq_map_of_replicate hR (k := 1) (by simp)
  obtain ⟨hH₀, rfl⟩ := hwH.eq_map_of_replicate hR (k := 2) (by simp)
  obtain ⟨g, hg, hgc⟩ := hR.exists_isOrdered _ Q H₀ L₀ N₀ v₀ w₀ h₃.isHeight hwQ.isHeight hcQ
    hcL hL₀ hN₀ hH₀
  exact ⟨g, Y', Z', Q, H₀, L₀, N₀, w₀, hg, hwQ.isHeight, hgc, hcL, hL₀, hN₀, hH₀, he.symm⟩

end FloerAnalysis
