/-
Lemmas only: the hat groups of a grid diagram of a link are symmetric.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.GridCopies
import Canon.Lemmas.Grid.SymmetryMinusHat
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.KnotFloer.HatInvariance

/-!
# The symmetry of the hat groups of a link

Exchanging the two kinds of decorations of a grid diagram keeps the rectangles that contain no
decoration, and changes the Maslov and the total Alexander grading by formulas.  The new diagram
presents the reverse of the link, as the transpose does, and the transpose has the hat groups of the
diagram.  So the hat group in the gradings `(d, i)` is that in the gradings `(d - 2 i, -i)`.

## Main results

* `ComparisonTheorems.HatHomology.nonempty_hatGroup_addEquiv_neg`: the symmetry.
-/

open Function FarFloer.Signs GridConcordance FurtherNotions.SignedKnotFloer
open _root_.Grid (Diagram SignAssignment)
open _root_.Grid.Diagram
open scoped DirectSum

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **Copies that go up** are copies that go down from the top. -/
theorem nonempty_copiedGroup_neg_addEquiv (M : ℤ → Type) [∀ b, AddCommGroup (M b)] (r : ℕ) :
    Nonempty (copiedGroup (fun k => M (-k)) r 0 ≃+ copiedGroup (fun k => M (k + r)) r 0) := by
  classical
  refine ⟨(LinearEquiv.piCongrLeft ℤ (fun s : Finset (Fin r) => M (-(0 - s.card)))
    compl_involutive.toPerm).symm.toAddEquiv.trans (AddEquiv.piCongrRight fun s =>
      levelCongr M ?_)⟩
  have h : s.card ≤ r := by simpa using s.card_le_univ
  simp only [Involutive.coe_toPerm, Finset.card_compl, Fintype.card_fin]
  omega

/-- Equal differentials have the same homology on equal sets. -/
theorem nonempty_supportedHomology_addEquiv_of_eq {α k : Type*} [CommRing k]
    {D D' : (α →₀ k) →ₗ[k] (α →₀ k)} {s s' t t' : Set α} (hD : D = D') (hs : s = s')
    (ht : t = t') : Nonempty (Finsupp.supportedHomology D s t ≃+
      Finsupp.supportedHomology D' s' t') := by
  subst hD hs ht
  exact ⟨AddEquiv.refl _⟩

variable {n : ℕ} (G : Diagram n) (S : SignAssignment n)

/-- Exchanging the decorations keeps the number of components. -/
theorem card_component_swapMarks :
    Fintype.card (swapMarks G).Component = Fintype.card G.Component :=
  Fintype.card_congr (Quotient.congrRight fun i j => by
    change Equiv.Perm.SameCycle (swapMarks G).next i j ↔ Equiv.Perm.SameCycle G.next i j
    rw [swapMarks_next, Equiv.Perm.sameCycle_inv])

variable {G} in
/-- Exchanging the decorations of a diagram with `r` columns more than its link has components takes
the gradings `M` and `A` to `M - 2 A - r` and `-A - r`. -/
theorem gradings_swapMarks {r : ℕ} (hr : Fintype.card G.Component + r = n)
    (x : Equiv.Perm (Fin n)) : (swapMarks G).maslov x = G.maslov x - 2 * G.totalAlexander x - r ∧
      (swapMarks G).totalAlexander x = -G.totalAlexander x - r := by
  have h₁ := G.maslov_sub_maslov_of_exchange (swapMarks G) rfl x
  have h₂ := (swapMarks G).maslov_sub_maslov_of_exchange G rfl x
  have h₃ : (n : ℚ) - Fintype.card G.Component = r :=
    sub_eq_iff_eq_add'.2 (by exact_mod_cast hr.symm)
  rw [← totalAlexander_cast, h₃] at h₁
  rw [← totalAlexander_cast, card_component_swapMarks, h₃] at h₂
  norm_cast at h₁ h₂
  omega

variable {G} in
/-- The tilde groups of the diagram with exchanged decorations. -/
theorem nonempty_tildeGroup_swapMarks_addEquiv {r : ℕ} (hr : Fintype.card G.Component + r = n)
    (b : ℤ × ℤ) : Nonempty (tildeGroup (swapMarks G) S b ≃+
      tildeGroup G S (b.1 - 2 * b.2 - r, -b.2 - r)) := by
  have h : ∀ b : ℤ × ℤ, {x | ((swapMarks G).maslov x, (swapMarks G).totalAlexander x) = b} =
      {x | (G.maslov x, G.totalAlexander x) = (b.1 - 2 * b.2 - r, -b.2 - r)} := fun b => by
    ext x
    obtain ⟨h₁, h₂⟩ := gradings_swapMarks hr x
    simp only [Set.mem_ofPred_eq, Prod.ext_iff]
    omega
  have h' : (swapMarks G).markCells = G.markCells := Set.ext fun p => or_comm
  have e : (((b + (1, 0)).1 - 2 * (b + (1, 0)).2 - r, -(b + (1, 0)).2 - r) : ℤ × ℤ) =
      (b.1 - 2 * b.2 - r, -b.2 - r) + (1, 0) := by
    ext <;> simp; ring
  exact nonempty_supportedHomology_addEquiv_of_eq (by rw [h']) (h b) ((h _).trans (by rw [e]))

variable (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})

/-- The hat groups of the diagram with exchanged decorations. -/
theorem nonempty_hatGroup_swapMarks_addEquiv
    (u' : {u : (swapMarks G).Component → Fin n // ∀ c, (swapMarks G).comp (u c) = c}) (b : ℤ × ℤ) :
    Nonempty (hatGroup G S u (b.1 - 2 * b.2, -b.2) ≃+ hatGroup (swapMarks G) S u' b) := by
  obtain ⟨r, hr⟩ : ∃ r, Fintype.card G.Component + r = n :=
    ⟨n - Fintype.card G.Component, Nat.add_sub_of_le (by
      simpa using Fintype.card_le_of_surjective _ G.comp_surjective)⟩
  have key := nonempty_addEquiv_hatGroup_of_copies (swapMarks G) S u'
    (M := fun b => hatGroup G S u (b.1 - 2 * b.2, -b.2)) (r := r) (s := 0)
    (by rw [card_component_swapMarks, hr]) (c := (-(r : ℤ), -(r : ℤ))) (fun b => ?_) b
  · obtain ⟨e⟩ := key
    exact ⟨e.trans (AddEquiv.cast (M := hatGroup (swapMarks G) S u') (by ext; simp; simp))⟩
  · obtain ⟨e₁⟩ := nonempty_copiedGroup_neg_addEquiv
      (fun k => hatGroup G S u ((b.1 - 2 * b.2, -b.2) + (k, k))) r
    obtain ⟨e₂⟩ := nonempty_tildeGroup_addEquiv_copiedGroup G S u hr (b.1 - 2 * b.2, -b.2)
    obtain ⟨e₃⟩ := nonempty_tildeGroup_swapMarks_addEquiv S hr (b + (-(r : ℤ), -(r : ℤ)) + (0, 0))
    obtain ⟨e₄⟩ := nonempty_copiedGroup_zero
      (fun k => tildeGroup (swapMarks G) S (b + (-(r : ℤ), -(r : ℤ)) + (k, k))) 0
    exact ⟨(copiesCongr (hatGroup G S u) fun t => by ext <;> simp <;> ring).trans
      (e₁.trans (e₂.symm.trans ((AddEquiv.cast (M := tildeGroup G S) (by
        ext <;> simp; ring)).trans (e₃.symm.trans e₄.symm))))⟩

/-- **The transpose** has the same hat groups, for some choice of columns. -/
theorem exists_nonempty_hatGroup_transpose_addEquiv :
    ∃ u' : {u : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (u c) = c}, ∀ b : ℤ × ℤ,
      Nonempty (hatGroup G S u b ≃+ hatGroup G.transpose S u' b) := by
  obtain ⟨ε, hε⟩ := G.exists_equiv_component_transpose
  let e := Fintype.equivFin G.Component
  let u' : {u : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (u c) = c} :=
    ⟨fun c => G.O (u.1 (ε.symm c)), fun c => by rw [← hε, u.2, Equiv.apply_symm_apply]⟩
  refine ⟨u', fun b => ?_⟩
  have h := (G.minusHatEquiv_transpose (k := ℤ) (u.1 ∘ e.symm) e (ε.symm.trans e) (fun c => by
    rw [Equiv.trans_apply, ← hε, Equiv.symm_apply_apply]) (S.isSignFunction ℤ)
      (S.isSignFunction ℤ)).2 b.1
  have h₁ : Finset.univ.image (u.1 ∘ e.symm) = Finset.univ.image u.1 := by
    rw [← Finset.image_image, Finset.image_univ_equiv]
  have h₂ : Finset.univ.image (G.O ∘ u.1 ∘ e.symm) = Finset.univ.image u'.1 := by
    rw [show G.O ∘ u.1 ∘ e.symm = u'.1 ∘ (e.symm.trans ε) from funext fun i => by simp [u'],
      ← Finset.image_image, Finset.image_univ_equiv]
  rw [h₁, h₂] at h
  let Φ : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)} ≃
      {s : G.transpose.Component → ℚ // ∑ c, s c = (b.2 : ℚ)} :=
    (Equiv.arrowCongr ε (Equiv.refl ℚ)).subtypeEquiv fun s =>
      Eq.congr_left (Equiv.sum_comp ε.symm s).symm
  obtain ⟨e₁⟩ := nonempty_hatGroup_addEquiv_directSum G S u b
  obtain ⟨e₂⟩ := nonempty_hatGroup_addEquiv_directSum G.transpose S u' b
  have key : ∀ s : {s : G.Component → ℚ // ∑ c, s c = (b.2 : ℚ)}, Nonempty
      (G.gridHomology ℤ S.sign (Finset.univ.image u.1) b.1 s.1 ≃+
        G.transpose.gridHomology ℤ S.sign (Finset.univ.image u'.1) b.1 (Φ s).1) := fun s => by
    have := h (s.1 ∘ e.symm)
    rwa [show (fun c => (s.1 ∘ e.symm) (e c)) = s.1 from funext fun c => by simp,
      show (fun c => (s.1 ∘ e.symm) ((ε.symm.trans e) c)) = (Φ s).1 from funext fun c => by
        simp [Φ]] at this
  exact ⟨e₁.trans ((DFinsupp.mapRange.addEquiv fun s => (key s).some).trans
    ((DirectSum.equivCongrLeft Φ.symm).symm.trans e₂.symm))⟩

/-- **The symmetry of the hat groups.** -/
theorem nonempty_hatGroup_addEquiv_neg (b : ℤ × ℤ) :
    Nonempty (hatGroup G S u (b.1 - 2 * b.2, -b.2) ≃+ hatGroup G S u b) := by
  obtain ⟨K, hK⟩ := G.exists_link_presents
  have hcomp : ∀ c : (swapMarks G).Component, ∃ i, (swapMarks G).comp i = c :=
    (swapMarks G).comp_surjective
  choose v hv using hcomp
  obtain ⟨u', hu'⟩ := exists_nonempty_hatGroup_transpose_addEquiv G S u
  have hcard : Fintype.card (swapMarks G).Component = Fintype.card G.transpose.Component :=
    (card_component_swapMarks G).trans
      (Fintype.card_congr G.exists_equiv_component_transpose.choose)
  have h : Nonempty (hatGroup (swapMarks G) S ⟨v, hv⟩ b ≃+ hatGroup G.transpose S u' b) := by
    change Nonempty (KnotFloer.hatHomology (swapMarks G) S ⟨v, hv⟩
      (b.1 + ((Fintype.card (swapMarks G).Component : ℚ) - 1) / 2) b.2 ≃+ _)
    rw [hcard]
    exact KnotFloer.nonempty_hatHomology_addEquiv_of_presents K.reverse (swapMarks G) G.transpose
      (presents_swapMarks hK) (presents_transpose hK) S S ⟨v, hv⟩ u' _ _
  exact ⟨(nonempty_hatGroup_swapMarks_addEquiv G S u ⟨v, hv⟩ b).some.trans
    (h.some.trans (hu' b).some.symm)⟩

end ComparisonTheorems.HatHomology

end
