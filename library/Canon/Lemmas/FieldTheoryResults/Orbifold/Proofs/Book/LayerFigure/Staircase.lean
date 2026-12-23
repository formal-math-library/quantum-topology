/-
The values of staircases of crossings between straight levels.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Sliced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.WordCrossing

/-!
# Staircases of crossings

A piece that is a diagram of some letters beside straight lines has as value the value of that
diagram on the block of its letters.  When the pieces of a diagram between successive levels move
a line past one letter each, the piece over all these levels is the staircase of the crossings.

## Main results

* `FieldTheoryResults.Orbifold.planarValue_besideLines`: a diagram beside straight lines.
* `FieldTheoryResults.Orbifold.planarValue_stairs`, `planarValue_stairsBar`: the two staircases.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue)

universe z v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The vertical ribbons over a boundary stay over its points. -/
theorem mem_of_mem_support_cylinderDiagram (W : Boundary V) {S : Set ℝ} (hW : ∀ a ∈ W.pts, a.1.2 ∈ S)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ W.cylinderDiagram.support) : p.2.1 ∈ S := by
  rcases mem_support_of_figure_eq_sup (T := ⊥)
      (W.figure_cylinderDiagram.trans (bot_sup_eq _).symm) hp with
    (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩) | (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩)
  · exact absurd hz (notMem_empty z)
  · exact absurd hw (notMem_empty w)
  · obtain ⟨a, ha, e⟩ := W.exists_eq_of_mem_cylinder hz
    rw [e]
    exact hW a ha
  · exact absurd hw (notMem_empty w)

variable [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ)

/-- **A diagram beside straight lines**: its value is that of the diagram on the block of its
letters. -/
theorem planarValue_besideLines {A B L R X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : X.IsCentred) (hY : Y.IsCentred) (hXp : X.pts = L.pts ∪ (A.pts ∪ R.pts))
    (hYp : Y.pts = L.pts ∪ (B.pts ∪ R.pts)) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi)
    (hhi : hi < 1) (hL : ∀ a ∈ L.pts, a.1.2 < lo) (hR : ∀ a ∈ R.pts, hi < a.1.2)
    (hAs : ∀ a ∈ A.pts, a.1.2 ∈ Ioo lo hi) (hBs : ∀ a ∈ B.pts, a.1.2 ∈ Ioo lo hi)
    (P : Diagram A B) (hP : ∀ p ∈ P.support, p.2.1 ∈ Ioo lo hi) (T : Diagram X Y)
    (hT : T.figure = L.cylinder ⊔ (P.figure ⊔ R.cylinder))
    (eX : X.colWord = L.colWord ++ (A.colWord ++ R.colWord))
    (eY : L.colWord ++ (B.colWord ++ R.colWord) = Y.colWord) :
    planarValue hθ T hX hY = (castIso signedObj eX).hom ≫
      blockOp signedObj L.colWord (planarValue hθ P hA hB) R.colWord ≫
        (castIso signedObj eY).hom := by
  have hLc : L.IsCentred := fun a ha => hX a (hXp ▸ Or.inl ha)
  have hRc : R.IsCentred := fun a ha => hX a (hXp ▸ Or.inr (Or.inr ha))
  -- the part on the right of the first line
  have hsub : ∀ {W A : Boundary V}, W.pts = L.pts ∪ (A.pts ∪ R.pts) →
      (∀ a ∈ A.pts, a.1.2 ∈ Ioo lo hi) → ∃ Z : Boundary V, Z.pts = A.pts ∪ R.pts ∧
        (W.IsCentred → Z.IsCentred) ∧ Z.colWord = A.colWord ++ R.colWord := by
    intro W A hW hA
    obtain ⟨Z, hZ, hZc⟩ := exists_subBoundary W {a | lo < a.1.2}
    have hZp : Z.pts = A.pts ∪ R.pts := by
      rw [hZ, hW]
      ext a
      constructor
      · rintro ⟨ha | ha, h⟩
        exacts [absurd h (hL a ha).asymm, ha]
      · rintro (ha | ha)
        exacts [⟨Or.inr (Or.inl ha), (hA a ha).1⟩, ⟨Or.inr (Or.inr ha), hlh.trans (hR a ha)⟩]
    exact ⟨Z, hZp, hZc, Boundary.colWord_eq_append hZp (c := hi) (fun a ha => (hA a ha).2) hR⟩
  obtain ⟨Z, hZp, hZc, eZ⟩ := hsub hXp hAs
  obtain ⟨Z', hZp', hZc', eZ'⟩ := hsub hYp hBs
  obtain ⟨H₁, hH₁, hv₁⟩ := exists_juxtaposedWord hθ hA hB hRc hRc (hZc hX) (hZc' hY) hZp hZp'
    (hlo.trans hlh) hhi P R.cylinderDiagram (fun p hp => (hP p hp).2)
    (fun p hp => mem_of_mem_support_cylinderDiagram R (S := Ioi hi) hR hp) eZ eZ'
  obtain ⟨H, hH, hv⟩ := exists_juxtaposedWord hθ hLc hLc (hZc hX) (hZc' hY) hX hY
    (by rw [hXp, hZp]) (by rw [hYp, hZp']) hlo (hlh.trans hhi) L.cylinderDiagram H₁
    (fun p hp => mem_of_mem_support_cylinderDiagram L (S := Iio lo) hL hp)
    (fun p hp => by
      rcases mem_support_of_figure_eq_sup hH₁ hp with h | h
      · exact (hP p (P.mem_support_iff_figure.2 h)).1
      · exact hlh.trans (mem_of_mem_support_cylinderDiagram R (S := Ioi hi) hR
          (R.cylinderDiagram.mem_support_iff_figure.2 h)))
    (eX.trans (congrArg _ eZ.symm)) (eY.symm.trans (congrArg _ eZ'.symm))
  have he : T.figure = H.figure := by
    rw [hT, hH, hH₁, L.figure_cylinderDiagram, R.figure_cylinderDiagram]
  rw [planarValue, presentedVal_eq_of_figure_eq hθ hX hY he, hv, hv₁,
    (isCentredEvaluation_presentedVal hθ).vertical hLc L.isVertical_cylinderDiagram,
    (isCentredEvaluation_presentedVal hθ).vertical hRc R.isVertical_cylinderDiagram]
  have key : ∀ {l a b r z z' w w' : List (V × Bool)} (ez : z = a ++ r) (ez' : z' = b ++ r)
      (ew : w = l ++ (a ++ r)) (ew' : l ++ (b ++ r) = w') (e : w = l ++ z) (e' : w' = l ++ z')
      (f : listObj signedObj a ⟶ listObj signedObj b),
      (castIso signedObj e).hom ≫ (appIso signedObj l z).hom ≫
          (𝟙 (listObj signedObj l) ⊗ₘ ((castIso signedObj ez).hom ≫
            (appIso signedObj a r).hom ≫ (f ⊗ₘ 𝟙 (listObj signedObj r)) ≫
              (appIso signedObj b r).inv ≫ (castIso signedObj ez'.symm).hom)) ≫
          (appIso signedObj l z').inv ≫ (castIso signedObj e'.symm).hom =
        (castIso signedObj ew).hom ≫ blockOp signedObj l f r ≫ (castIso signedObj ew').hom := by
    intro l a b r z z' w w' ez ez' ew ew' e e' f
    subst ez ez' ew ew'
    simp only [castIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id, id_tensorHom,
      tensorHom_id, blockOp, listWhiskerLeft_eq]
  simp only [Category.id_comp, Iso.inv_hom_id]
  exact key eZ eZ' eX eY (eX.trans (congrArg _ eZ.symm)) (eY.symm.trans (congrArg _ eZ'.symm)) _

variable {ι : Type z} {a : ι → V × Bool} {t : V × Bool} {A B : Boundary V}

/-- **A staircase**: pieces between successive levels in which a line passes one letter each, from
the last to the first, make the staircase of the crossings. -/
theorem planarValue_stairs
    (c : ∀ i, signedObj (a i) ⊗ signedObj t ⟶ signedObj t ⊗ signedObj (a i))
    (post : List (V × Bool)) (E : Diagram A B) : ∀ (l : List ι) (_ : l ≠ []) (pre : List (V × Bool))
    {z : ℕ → ℝ} {X : ℕ → Boundary V} (hX : ∀ k, (X k).IsCentred),
    0 ≤ z l.length → z 0 ≤ 1 → (∀ k < l.length, z (k + 1) < z k) →
    (∀ k ≤ l.length, E.toSurface.IsCut (z k) ∧
      (X k).toSurface.IsSection E.toSurface.figure (z k)) →
    (∀ k (hk : k < l.length), ∀ T : Diagram (X (k + 1)) (X k), IsPiece T E (z (k + 1)) (z k) →
      ∃ (e : (X (k + 1)).colWord =
          (pre ++ (l.take k).map a) ++ ([a l[k], t] ++ ((l.drop (k + 1)).map a ++ post)))
        (e' : (pre ++ (l.take k).map a) ++ ([t, a l[k]] ++ ((l.drop (k + 1)).map a ++ post)) =
          (X k).colWord),
        planarValue hθ T (hX (k + 1)) (hX k) = (castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ post) ≫ (castIso signedObj e').hom) →
    ∀ T : Diagram (X l.length) (X 0), IsPiece T E (z l.length) (z 0) →
      ∀ (e : (X l.length).colWord = pre ++ ((l.map a ++ [t]) ++ post))
        (e' : pre ++ ((t :: l.map a) ++ post) = (X 0).colWord),
        planarValue hθ T (hX l.length) (hX 0) = (castIso signedObj e).hom ≫
          blockOp signedObj pre (wordCrossing signedObj a t c l) post ≫
            (castIso signedObj e').hom
  | [], h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [i], _, pre, z, X, hX, _, _, _, _, hv => fun T hT e e' => by
    obtain ⟨f, f', hf⟩ := hv 0 zero_lt_one T hT
    have key : ∀ {F : listObj signedObj (X 1).colWord ⟶ listObj signedObj (X 0).colWord},
        F = (castIso signedObj f).hom ≫ blockOp signedObj (pre ++ []) (pairOp signedObj (c i))
          ([] ++ post) ≫ (castIso signedObj f').hom →
        F = (castIso signedObj e).hom ≫
          blockOp signedObj pre (wordCrossing signedObj a t c [i]) post ≫
            (castIso signedObj e').hom := by
      intro F hF
      rw [hF, blockOp_wordCrossing_singleton]
      simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
      exact castIso_blockOp_congr signedObj _ (List.append_nil pre) (List.nil_append post) _ _ _ _
    exact key hf
  | i :: j :: l, _, pre, z, X, hX, h0, h1, hz, hcut, hv => fun T hT e e' => by
    have hlen : 0 < (i :: j :: l).length := Nat.succ_pos _
    obtain ⟨c₁, s₁⟩ := hcut 1 hlen
    obtain ⟨c₀, s₀⟩ := hcut 0 (Nat.zero_le _)
    obtain ⟨cn, sn⟩ := hcut _ le_rfl
    have hz₁ : z (j :: l).length.succ < z 1 := by
      have : ∀ k, k < (j :: l).length → z (k + 2) < z (k + 1) := fun k hk => hz _ (by simpa using hk)
      have hmono : ∀ k, 1 ≤ k → k ≤ (j :: l).length → z (k + 1) < z 1 := fun k h => by
        induction k, h using Nat.le_induction with
        | base => exact fun _ => this 0 (by simp)
        | succ k _ ih => exact fun hk => (this k (by omega)).trans (ih (by omega))
      exact hmono _ (by simp) le_rfl
    have e₁ : (X 1).colWord = (pre ++ [a i]) ++ ((t :: (j :: l).map a) ++ post) := by
      obtain ⟨T₀, hT₀⟩ := E.exists_piece c₁ c₀ ((h0.trans hz₁.le)) (hz 0 hlen) h1 s₁ s₀
      obtain ⟨f, -, -⟩ := hv 0 hlen T₀ hT₀
      simpa [List.append_assoc] using f
    have eₙ : (X (j :: l).length.succ).colWord =
        (pre ++ [a i]) ++ (((j :: l).map a ++ [t]) ++ post) := by
      simpa [List.append_assoc] using e
    rw [planarValue_of_cuts hθ h0 hz₁ (hz 0 hlen) h1 cn c₁ c₀ (hX _) (hX _) (hX _) sn s₁ s₀
      (φ := (castIso signedObj eₙ).hom ≫
        blockOp signedObj (pre ++ [a i]) (wordCrossing signedObj a t c (j :: l)) post ≫
          (castIso signedObj e₁.symm).hom)
      (ψ := (castIso signedObj (by simpa [List.append_assoc] using e₁)).hom ≫
        blockOp signedObj pre (pairOp signedObj (c i)) ((j :: l).map a ++ post) ≫
          (castIso signedObj (by simpa [List.append_assoc] using e')).hom)
      (fun T₁ hT₁ => planarValue_stairs c post E (j :: l) (List.cons_ne_nil j l) (pre ++ [a i])
        (z := fun k => z (k + 1)) (X := fun k => X (k + 1)) (fun k => hX _) h0
        ((hz 0 hlen).le.trans h1) (fun k hk => hz _ (Nat.succ_lt_succ hk))
        (fun k hk => hcut _ (Nat.succ_le_succ hk))
        (fun k hk U hU => by
          obtain ⟨f, f', hf⟩ := hv (k + 1) (Nat.succ_lt_succ hk) U hU
          refine ⟨by simpa [List.append_assoc] using f, by simpa [List.append_assoc] using f', ?_⟩
          exact hf.trans (castIso_blockOp_congr signedObj (pairOp signedObj (c (j :: l)[k]))
            (show pre ++ ((i :: j :: l).take (k + 1)).map a =
              pre ++ [a i] ++ ((j :: l).take k).map a by simp) rfl _ _ _ _))
        T₁ hT₁ eₙ e₁.symm)
      (fun T₀ hT₀ => by
        obtain ⟨f, f', hf⟩ := hv 0 hlen T₀ hT₀
        exact hf.trans (castIso_blockOp_congr signedObj (pairOp signedObj (c i))
          (List.append_nil pre) rfl _ _ _ _))
      hT]
    conv_rhs => rw [blockOp_wordCrossing_cons]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

/-- **A staircase back**: the line passes the letters from the first to the last. -/
theorem planarValue_stairsBar
    (c : ∀ i, signedObj t ⊗ signedObj (a i) ⟶ signedObj (a i) ⊗ signedObj t)
    (post : List (V × Bool)) (E : Diagram A B) : ∀ (l : List ι) (_ : l ≠ []) (pre : List (V × Bool))
    {z : ℕ → ℝ} {X : ℕ → Boundary V} (hX : ∀ k, (X k).IsCentred),
    0 ≤ z 0 → z l.length ≤ 1 → (∀ k < l.length, z k < z (k + 1)) →
    (∀ k ≤ l.length, E.toSurface.IsCut (z k) ∧
      (X k).toSurface.IsSection E.toSurface.figure (z k)) →
    (∀ k (hk : k < l.length), ∀ T : Diagram (X k) (X (k + 1)), IsPiece T E (z k) (z (k + 1)) →
      ∃ (e : (X k).colWord =
          (pre ++ (l.take k).map a) ++ ([t, a l[k]] ++ ((l.drop (k + 1)).map a ++ post)))
        (e' : (pre ++ (l.take k).map a) ++ ([a l[k], t] ++ ((l.drop (k + 1)).map a ++ post)) =
          (X (k + 1)).colWord),
        planarValue hθ T (hX k) (hX (k + 1)) = (castIso signedObj e).hom ≫
          blockOp signedObj (pre ++ (l.take k).map a) (pairOp signedObj (c l[k]))
            ((l.drop (k + 1)).map a ++ post) ≫ (castIso signedObj e').hom) →
    ∀ T : Diagram (X 0) (X l.length), IsPiece T E (z 0) (z l.length) →
      ∀ (e : (X 0).colWord = pre ++ ((t :: l.map a) ++ post))
        (e' : pre ++ ((l.map a ++ [t]) ++ post) = (X l.length).colWord),
        planarValue hθ T (hX 0) (hX l.length) = (castIso signedObj e).hom ≫
          blockOp signedObj pre (wordCrossingBar signedObj a t c l) post ≫
            (castIso signedObj e').hom
  | [], h, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | [i], _, pre, z, X, hX, _, _, _, _, hv => fun T hT e e' => by
    obtain ⟨f, f', hf⟩ := hv 0 zero_lt_one T hT
    have key : ∀ {F : listObj signedObj (X 0).colWord ⟶ listObj signedObj (X 1).colWord},
        F = (castIso signedObj f).hom ≫ blockOp signedObj (pre ++ []) (pairOp signedObj (c i))
          ([] ++ post) ≫ (castIso signedObj f').hom →
        F = (castIso signedObj e).hom ≫
          blockOp signedObj pre (wordCrossingBar signedObj a t c [i]) post ≫
            (castIso signedObj e').hom := by
      intro F hF
      rw [hF, blockOp_wordCrossingBar_singleton]
      simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]
      exact castIso_blockOp_congr signedObj _ (List.append_nil pre) (List.nil_append post) _ _ _ _
    exact key hf
  | i :: j :: l, _, pre, z, X, hX, h0, h1, hz, hcut, hv => fun T hT e e' => by
    have hlen : 0 < (i :: j :: l).length := Nat.succ_pos _
    obtain ⟨c₁, s₁⟩ := hcut 1 hlen
    obtain ⟨c₀, s₀⟩ := hcut 0 (Nat.zero_le _)
    obtain ⟨cn, sn⟩ := hcut _ le_rfl
    have hz₁ : z 1 < z (j :: l).length.succ := by
      have : ∀ k, k < (j :: l).length → z (k + 1) < z (k + 2) := fun k hk => hz _ (by simpa using hk)
      have hmono : ∀ k, 1 ≤ k → k ≤ (j :: l).length → z 1 < z (k + 1) := fun k h => by
        induction k, h using Nat.le_induction with
        | base => exact fun _ => this 0 (by simp)
        | succ k _ ih => exact fun hk => (ih (by omega)).trans (this k (by omega))
      exact hmono _ (by simp) le_rfl
    have e₁ : (X 1).colWord = (pre ++ [a i]) ++ ((t :: (j :: l).map a) ++ post) := by
      obtain ⟨T₀, hT₀⟩ := E.exists_piece c₀ c₁ h0 (hz 0 hlen) (hz₁.le.trans h1) s₀ s₁
      obtain ⟨-, f', -⟩ := hv 0 hlen T₀ hT₀
      simpa [List.append_assoc] using f'.symm
    have eₙ : (pre ++ [a i]) ++ (((j :: l).map a ++ [t]) ++ post) =
        (X (j :: l).length.succ).colWord := by
      simpa [List.append_assoc] using e'
    rw [planarValue_of_cuts hθ h0 (hz 0 hlen) hz₁ h1 c₀ c₁ cn (hX _) (hX _) (hX _) s₀ s₁ sn
      (φ := (castIso signedObj (by simpa [List.append_assoc] using e)).hom ≫
        blockOp signedObj pre (pairOp signedObj (c i)) ((j :: l).map a ++ post) ≫
          (castIso signedObj (by simpa [List.append_assoc] using e₁.symm)).hom)
      (ψ := (castIso signedObj e₁).hom ≫
        blockOp signedObj (pre ++ [a i]) (wordCrossingBar signedObj a t c (j :: l)) post ≫
          (castIso signedObj eₙ).hom)
      (fun T₀ hT₀ => by
        obtain ⟨f, f', hf⟩ := hv 0 hlen T₀ hT₀
        exact hf.trans (castIso_blockOp_congr signedObj (pairOp signedObj (c i))
          (List.append_nil pre) rfl _ _ _ _))
      (fun T₁ hT₁ => planarValue_stairsBar c post E (j :: l) (List.cons_ne_nil j l) (pre ++ [a i])
        (z := fun k => z (k + 1)) (X := fun k => X (k + 1)) (fun k => hX _)
        (h0.trans (hz 0 hlen).le) h1 (fun k hk => hz _ (Nat.succ_lt_succ hk))
        (fun k hk => hcut _ (Nat.succ_le_succ hk))
        (fun k hk U hU => by
          obtain ⟨f, f', hf⟩ := hv (k + 1) (Nat.succ_lt_succ hk) U hU
          refine ⟨by simpa [List.append_assoc] using f, by simpa [List.append_assoc] using f', ?_⟩
          exact hf.trans (castIso_blockOp_congr signedObj (pairOp signedObj (c (j :: l)[k]))
            (show pre ++ ((i :: j :: l).take (k + 1)).map a =
              pre ++ [a i] ++ ((j :: l).take k).map a by simp) rfl _ _ _ _))
        T₁ hT₁ e₁ eₙ)
      hT]
    conv_rhs => rw [blockOp_wordCrossingBar_cons]
    simp only [Category.assoc, castIso_hom_trans, castIso_hom_trans_assoc]

end FieldTheoryResults.Orbifold

end
