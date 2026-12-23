/-
Hat link Floer homology is symmetric in the Alexander multi-grading.
-/
import Canon.Lemmas.Grid.ComponentEquiv
import Canon.Lemmas.Grid.EulerCharacteristic
import Canon.Lemmas.Grid.HalfTurnGrading
import Canon.Lemmas.Grid.SignedTensorV
import Canon.Lemmas.Grid.SymmetryMinusHat
import Canon.Lemmas.Grid.TotalAlexander
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Canon.Lemmas.KnotFloer.HatInvariance
import Canon.Lemmas.StatementNotions.SuturedFloer.Cancellation

/-!
# The symmetry of hat link Floer homology

Exchanging the two kinds of decorations of a grid diagram keeps the rectangles without
decorations, so the complex with all variables set to zero stays the same and only its gradings
change.  That complex computes the hat homology tensored with a free module; as finitely generated
abelian groups cancel from products, the hat homology in the bidegree `(d, s)` is that of the new
diagram in the bidegree `(d - 2 ∑ s, -s)`.  The new diagram presents the reversed link, and so does
the transposed one, whose homology is that of the diagram.

## Main results

* `Checks.LinkFloer.nonempty_addEquiv_neg`: the symmetry, with integer coefficients and for links
  with any number of components.
* `Checks.LinkFloer.nonempty_addEquiv_reverse`: reversing the orientation of the link keeps the
  groups.
* `Checks.LinkFloer.nonempty_hatHomology_addEquiv_neg`: the conjugation symmetry of hat knot Floer
  homology.
-/

namespace Checks.LinkFloer

open Finset Grid Grid.Diagram GridConcordance KnotFloer

variable {n : ℕ}

/-! ### Cancelling a free factor -/

/-- Two groups with one element are isomorphic. -/
theorem nonempty_addEquiv_of_subsingleton {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (hA : Subsingleton A) (hB : Subsingleton B) : Nonempty (A ≃+ B) :=
  have := uniqueOfSubsingleton (0 : A)
  have := uniqueOfSubsingleton (0 : B)
  ⟨AddEquiv.ofUnique⟩

/-- Two families of finitely generated abelian groups, indexed by bidegrees and zero in high
degrees, are isomorphic if their tensor products with one finite product of copies of `ℤ ⊕ ℤ[1]`
are. -/
theorem nonempty_addEquiv_of_pi {F C : Type} [Fintype F] [DecidableEq F] (w : F → C → ℚ)
    (H H' : ℤ → (C → ℚ) → Type) [∀ d s, AddCommGroup (H d s)] [∀ d s, AddCommGroup (H' d s)]
    (hfg : ∀ d s, Module.Finite ℤ (H d s)) (N : ℤ) (hN : ∀ d s, N < d → Subsingleton (H d s))
    (hN' : ∀ d s, N < d → Subsingleton (H' d s)) (P : (C → ℚ) → Prop)
    (hP : ∀ s, P s → ∀ T : Finset F, P (s + ∑ x ∈ T, w x))
    (h : ∀ d s, P s → Nonempty ((∀ T : Finset F, H (d + T.card) (s + ∑ x ∈ T, w x)) ≃+
      ∀ T : Finset F, H' (d + T.card) (s + ∑ x ∈ T, w x))) (d : ℤ) (s : C → ℚ) (hs : P s) :
    Nonempty (H d s ≃+ H' d s) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, N < d + k := ⟨(N + 1 - d).toNat, by omega⟩
  induction k using Nat.strong_induction_on generalizing d s with
  | _ k ih =>
  by_cases hd : N < d
  · exact nonempty_addEquiv_of_subsingleton (hN d s hd) (hN' d s hd)
  have hcast : ∀ (d' : ℤ) (s' : C → ℚ), d' = d → s' = s → Nonempty (H d' s' ≃+ H' d' s') →
      Nonempty (H d s ≃+ H' d s) := by
    rintro _ _ rfl rfl h
    exact h
  refine hcast (d + (∅ : Finset F).card) (s + ∑ x ∈ (∅ : Finset F), w x) (by simp) (by simp) ?_
  have hsplit : ∀ (A : Finset F → Type) [∀ T, AddCommGroup (A T)],
      Nonempty ((∀ T, A T) ≃+ A ∅ × ∀ T : {T : Finset F // T ≠ ∅}, A T) := fun A _ =>
    ⟨{ Equiv.piSplitAt ∅ A with map_add' := fun _ _ => rfl }⟩
  obtain ⟨e⟩ := h d s hs
  obtain ⟨e₁⟩ := hsplit fun T => H (d + T.card) (s + ∑ x ∈ T, w x)
  obtain ⟨e₂⟩ := hsplit fun T => H' (d + T.card) (s + ∑ x ∈ T, w x)
  have hrest : ∀ T : {T : Finset F // T ≠ ∅}, Nonempty
      (H (d + T.1.card) (s + ∑ x ∈ T.1, w x) ≃+ H' (d + T.1.card) (s + ∑ x ∈ T.1, w x)) :=
    fun T => by
      have hT : 0 < T.1.card := card_pos.2 (nonempty_iff_ne_empty.2 T.2)
      exact ih (k - T.1.card) (by omega) _ _ (hP s hs T.1) (by omega)
  have : AddGroup.FG (∀ T : {T : Finset F // T ≠ ∅}, H (d + T.1.card) (s + ∑ x ∈ T.1, w x)) := by
    have := fun T : {T : Finset F // T ≠ ∅} => hfg (d + T.1.card) (s + ∑ x ∈ T.1, w x)
    exact Module.Finite.iff_addGroup_fg.1 inferInstance
  exact StatementNotions.SuturedFloer.nonempty_addEquiv_of_prod (e₁.symm.trans (e.trans (e₂.trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.piCongrRight fun T => (hrest T).some.symm)))))

/-! ### Exchanging the decorations -/

/-- The components of a diagram and of the diagram with exchanged decorations. -/
def swapComponent (G : Diagram n) : G.Component ≃ (swapMarks G).Component :=
  Quotient.congr (Equiv.refl _) fun a b => by
    have h := swapMarks_comp_eq_iff G (i := a) (j := b)
    rw [comp_eq_comp_iff, comp_eq_comp_iff] at h
    exact h.symm

/-- The component of a column after the exchange corresponds to its component before it. -/
theorem swapComponent_comp (G : Diagram n) (i : Fin n) :
    swapComponent G (G.comp i) = (swapMarks G).comp i := rfl

/-- Corresponding components have the same columns. -/
theorem columns_swapComponent (G : Diagram n) (c : G.Component) :
    (swapMarks G).columns (swapComponent G c) = G.columns c := by
  ext i
  simp only [columns, mem_filter, mem_univ, true_and]
  rw [← swapComponent_comp, EmbeddingLike.apply_eq_iff_eq]

/-- Corresponding components have equally many columns. -/
theorem numO_swapComponent (G : Diagram n) (c : G.Component) :
    (swapMarks G).numO (swapComponent G c) = G.numO c := by
  rw [numO, columns_swapComponent, numO]

/-- The Alexander function of a component after the exchange. -/
theorem alexander_swapMarks (G : Diagram n) (x : Equiv.Perm (Fin n)) (c : G.Component) :
    (swapMarks G).alexander x (swapComponent G c) = -G.alexander x c - (G.numO c - 1) := by
  unfold alexander
  rw [columns_swapComponent, numO_swapComponent, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  simp only [swapMarks]
  push_cast
  ring

/-- The Maslov function after the exchange. -/
theorem maslov_swapMarks (G : Diagram n) (x : Equiv.Perm (Fin n)) :
    (((swapMarks G).maslov x : ℤ) : ℚ) =
      G.maslov x - 2 * ∑ c, G.alexander x c - (n - Fintype.card G.Component) := by
  have h := G.maslov_sub_maslov_of_exchange (swapMarks G) rfl x
  push_cast at h
  linarith

/-- With all variables set to zero the exchange keeps the differential: it counts the rectangles
without decorations. -/
theorem gridBoundary_swapMarks (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    (swapMarks G).gridBoundary ℤ S univ = G.gridBoundary ℤ S univ := by
  have h : (swapMarks G).blockedBoundary ℤ S univ = G.blockedBoundary ℤ S univ := by
    unfold blockedBoundary
    refine congrArg _ (funext fun g => sum_congr (filter_congr fun r _ => ?_) fun r hr => ?_)
    · simp only [swapMarks, mem_univ, true_implies]
      tauto
    · simp only [mem_filter, mem_univ, true_and, true_implies] at hr
      have h₁ : G.rectExponent r.rect = 0 := funext fun i => by simp [rectExponent, hr.2.2 i]
      have h₂ : (swapMarks G).rectExponent r.rect = 0 := funext fun i => by
        simp only [rectExponent, swapMarks, hr.2.1 i, Pi.zero_apply, Int.toNat_zero]
      rw [h₁, h₂]
  unfold gridBoundary
  rw [h]

/-- The generators of a bidegree are, after the exchange, those of another one. -/
theorem gradedPiece_swapMarks (G : Diagram n) (d e : ℤ) (s : G.Component → ℚ)
    (he : (e : ℚ) = 2 * ∑ c, s c) :
    (swapMarks G).gradedPiece ℤ univ (d - e - (n - Fintype.card G.Component))
      (fun c => -s ((swapComponent G).symm c) - ((swapMarks G).numO c - 1)) =
      G.gradedPiece ℤ univ d s := by
  unfold gradedPiece
  refine congrArg _ (Set.ext fun g => and_congr_right fun hg => ?_)
  have hg' : g.2 = 0 := funext fun i => hg i (mem_univ i)
  simp only [generatorDegree, hg', Pi.zero_apply, Nat.cast_zero, sum_const_zero, mul_zero, sub_zero,
    Prod.mk.injEq]
  have hA : ((fun c => (swapMarks G).alexander g.1 c) =
      fun c => -s ((swapComponent G).symm c) - ((swapMarks G).numO c - 1)) ↔
      (fun c => G.alexander g.1 c) = s := by
    constructor
    · intro h
      funext c
      have := congrFun h (swapComponent G c)
      simp only [alexander_swapMarks, numO_swapComponent, Equiv.symm_apply_apply] at this
      linarith
    · intro h
      funext c
      obtain ⟨c, rfl⟩ := (swapComponent G).surjective c
      rw [alexander_swapMarks, numO_swapComponent, Equiv.symm_apply_apply, ← congrFun h c]
  rw [hA]
  refine and_congr_left fun h => ?_
  have hM := maslov_swapMarks G g.1
  rw [show ∑ c, G.alexander g.1 c = ∑ c, s c from sum_congr rfl fun c _ => congrFun h c] at hM
  rw [← @Int.cast_inj ℚ, ← @Int.cast_inj ℚ, hM]
  push_cast
  rw [he]
  constructor <;> intro h <;> linarith

/-- The homology with all variables set to zero, in the two bidegrees. -/
theorem gridHomology_swapMarks (G : Diagram n) (S : EmptyRectB n → ℤˣ) (d e : ℤ)
    (s : G.Component → ℚ) (he : (e : ℚ) = 2 * ∑ c, s c) :
    (swapMarks G).gridHomology ℤ S univ (d - e - (n - Fintype.card G.Component))
      (fun c => -s ((swapComponent G).symm c) - ((swapMarks G).numO c - 1)) =
      G.gridHomology ℤ S univ d s := by
  unfold gridHomology
  rw [gridBoundary_swapMarks, gradedPiece_swapMarks G d e s he,
    show d - e - (n - Fintype.card G.Component : ℤ) + 1 =
      d + 1 - e - (n - Fintype.card G.Component) by ring, gradedPiece_swapMarks G (d + 1) e s he]

/-! ### The hat homology after the exchange -/

/-- The factors of the free module that distinguishes the two homologies, after the exchange. -/
def swapFactor (G : Diagram n) : (Σ c : G.Component, Fin (G.numO c - 1)) ≃
    Σ c : (swapMarks G).Component, Fin ((swapMarks G).numO c - 1) :=
  Equiv.sigmaCongr (swapComponent G) fun c => finCongr (by rw [numO_swapComponent])

/-- A set of factors and the complementary set after the exchange. -/
def complFactor (G : Diagram n) : Finset (Σ c : G.Component, Fin (G.numO c - 1)) ≃
    Finset (Σ c : (swapMarks G).Component, Fin ((swapMarks G).numO c - 1)) :=
  (swapFactor G).finsetCongr.trans (compl_involutive.toPerm _)

/-- The set of factors that corresponds to `T` after the exchange is the complement of the image of
`T`. -/
theorem complFactor_apply (G : Diagram n) (T : Finset (Σ c : G.Component, Fin (G.numO c - 1))) :
    complFactor G T = (T.map (swapFactor G).toEmbedding)ᶜ := rfl

/-- Every component has a column. -/
theorem numO_pos (G : Diagram n) (c : G.Component) : 0 < G.numO c := by
  obtain ⟨i, rfl⟩ := G.comp_surjective c
  exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩

/-- The number of factors is the grid number minus the number of components. -/
theorem card_factor (G : Diagram n) :
    ((Fintype.card (Σ c : G.Component, Fin (G.numO c - 1)) : ℕ) : ℤ) =
      n - Fintype.card G.Component := by
  have h : (∑ c, (G.numO c : ℤ)) = n := by exact_mod_cast G.sum_card_columns
  rw [Fintype.card_sigma]
  push_cast
  rw [← h, ← Finset.card_univ, card_eq_sum_ones]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun c _ => by
    have := numO_pos G c
    rw [Fintype.card_fin]
    omega

/-- All factors together have one factor less than columns on each component. -/
theorem sum_single_factor (G : Diagram n) (c : G.Component) :
    (∑ x : Σ c : G.Component, Fin (G.numO c - 1), (Pi.single x.1 1 : G.Component → ℚ)) c =
      G.numO c - 1 := by
  rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single c fun c' hc' => by
    simp [Pi.single_eq_of_ne hc'.symm]]
  simp [Nat.cast_sub (numO_pos G c)]

/-- The entries of a set of factors add up to their number. -/
theorem sum_sum_single {C : Type} [Fintype C] [DecidableEq C] {m : C → ℕ}
    (T : Finset (Σ c : C, Fin (m c))) :
    ∑ c, (∑ x ∈ T, (Pi.single x.1 1 : C → ℚ)) c = T.card := by
  simp [Finset.sum_apply, sum_comm (s := univ)]

/-- The exchange of the decorations carries the hat homology in the bidegree `(d, s)` to that in
the bidegree `(d - 2 ∑ s, -s)`. -/
theorem nonempty_addEquiv_swapMarks (G : Diagram n) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : (swapMarks G).Component → Fin n // ∀ c, (swapMarks G).comp (u c) = c}) (d e : ℤ)
    (s : G.Component → ℚ) (he : (e : ℚ) = 2 * ∑ c, s c) :
    Nonempty (hatLinkHomology G S u d s ≃+
      hatLinkHomology (swapMarks G) S u' (d - e) fun c => -s ((swapComponent G).symm c)) := by
  classical
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : Equiv.Perm (Fin n) => G.maslov x).bddAbove
  obtain ⟨N', hN'⟩ := (Set.finite_range fun x : Equiv.Perm (Fin n) => (swapMarks G).maslov x +
    ⌊2 * ∑ c, -(swapMarks G).alexander x (swapComponent G c)⌋).bddAbove
  have hfloor : ∀ (e : ℤ) (s : G.Component → ℚ), (e : ℚ) = 2 * ∑ c, s c →
      ⌊2 * ∑ c, s c⌋ = e := fun e s h => by rw [← h, Int.floor_intCast]
  have hsum : ∀ (e : ℤ) (s : G.Component → ℚ), (e : ℚ) = 2 * ∑ c, s c →
      ∀ T : Finset (Σ c : G.Component, Fin (G.numO c - 1)),
        ((e + 2 * T.card : ℤ) : ℚ) = 2 * ∑ c, (s + ∑ x ∈ T, Pi.single x.1 1 : G.Component → ℚ) c :=
    fun e s h T => by
      simp only [Pi.add_apply, sum_add_distrib, sum_sum_single]
      push_cast
      rw [h]
      ring
  have key := nonempty_addEquiv_of_pi (F := Σ c : G.Component, Fin (G.numO c - 1))
    (fun x => Pi.single x.1 1)
    (fun d s => G.gridHomology ℤ S.sign (univ.image u.1) d s)
    (fun d s => (swapMarks G).gridHomology ℤ S.sign (univ.image u'.1) (d - ⌊2 * ∑ c, s c⌋)
      fun c => -s ((swapComponent G).symm c))
    (fun d s => G.finite_gridHomology ℤ S.sign _ d s) (max N N') (fun d s hd => ?_)
    (fun d s hd => ?_) (fun s => ∃ e : ℤ, (e : ℚ) = 2 * ∑ c, s c)
    (fun s ⟨e, he⟩ T => ⟨_, hsum e s he T⟩) ?_ d s ⟨e, he⟩
  · rwa [hfloor e s he] at key
  · by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    obtain ⟨x, hx, -⟩ := G.exists_state_of_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
      (univ.image u.1) (fun c => ⟨u.1 c, mem_image_of_mem _ (mem_univ c), u.2 c⟩) d s h
    have := hN ⟨x, hx⟩
    omega
  · by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    obtain ⟨x, hx, hs⟩ := (swapMarks G).exists_state_of_nontrivial_gridHomology ℤ
      (S.isSignFunction ℤ) (univ.image u'.1)
      (fun c => ⟨u'.1 c, mem_image_of_mem _ (mem_univ c), u'.2 c⟩) _ _ h
    have := hN' ⟨x, rfl⟩
    simp only [hx, hs, Equiv.symm_apply_apply, neg_neg] at this
    omega
  · rintro d s ⟨e, he⟩
    obtain ⟨φ₁⟩ := G.nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction ℤ
      (S.isSignFunction ℤ) u.1 u.2 d s
    obtain ⟨φ₂⟩ := (swapMarks G).nonempty_gridHomology_univ_equiv_tensorV_of_isSignFunction ℤ
      (S.isSignFunction ℤ) u'.1 u'.2 (d - e - (n - Fintype.card G.Component))
      (fun c => -s ((swapComponent G).symm c) - ((swapMarks G).numO c - 1))
    rw [gridHomology_swapMarks G S.sign d e s he] at φ₂
    have hK : ∀ (d₁ d₂ : ℤ) (t₁ t₂ : (swapMarks G).Component → ℚ), d₁ = d₂ → t₁ = t₂ →
        Nonempty ((swapMarks G).gridHomology ℤ S.sign (univ.image u'.1) d₁ t₁ ≃+
          (swapMarks G).gridHomology ℤ S.sign (univ.image u'.1) d₂ t₂) := by
      rintro d _ t _ rfl rfl
      exact ⟨AddEquiv.refl _⟩
    have hT : ∀ T : Finset (Σ c : G.Component, Fin (G.numO c - 1)),
        Nonempty ((swapMarks G).gridHomology ℤ S.sign (univ.image u'.1)
            (d - e - (n - Fintype.card G.Component) + (complFactor G T).card)
            ((fun c => -s ((swapComponent G).symm c) - ((swapMarks G).numO c - 1)) +
              ∑ x ∈ complFactor G T, Pi.single x.1 1) ≃+
          (swapMarks G).gridHomology ℤ S.sign (univ.image u'.1)
            (d + T.card - ⌊2 * ∑ c, (s + ∑ x ∈ T, Pi.single x.1 1 : G.Component → ℚ) c⌋)
            fun c => -(s + ∑ x ∈ T, Pi.single x.1 1 : G.Component → ℚ)
              ((swapComponent G).symm c)) := fun T => by
      refine hK _ _ _ _ ?_ (funext fun c => ?_)
      · rw [hfloor _ _ (hsum e s he T), complFactor_apply, card_compl, card_map,
          Nat.cast_sub ((card_map (swapFactor G).toEmbedding (s := T)) ▸ card_le_univ _),
          ← Fintype.card_congr (swapFactor G), card_factor]
        ring
      · obtain ⟨c, rfl⟩ := (swapComponent G).surjective c
        have h₁ := sum_single_factor (swapMarks G) (swapComponent G c)
        rw [← sum_compl_add_sum (T.map (swapFactor G).toEmbedding), Pi.add_apply] at h₁
        have h₂ : (∑ x ∈ T.map (swapFactor G).toEmbedding,
            (Pi.single x.1 1 : (swapMarks G).Component → ℚ)) (swapComponent G c) =
            (∑ x ∈ T, (Pi.single x.1 1 : G.Component → ℚ)) c := by
          rw [sum_map, Finset.sum_apply, Finset.sum_apply]
          refine sum_congr rfl fun x _ => ?_
          simp [Pi.single_apply, swapFactor, Equiv.sigmaCongr]
        rw [h₂] at h₁
        simp only [Pi.add_apply, Equiv.symm_apply_apply, complFactor_apply]
        linarith
    exact ⟨(φ₁.symm.trans φ₂).toAddEquiv.trans ((LinearEquiv.piCongrLeft' ℤ _
      (complFactor G).symm).toAddEquiv.trans (AddEquiv.piCongrRight fun T => (hT T).some))⟩

/-! ### The symmetry -/

/-- **Hat link Floer homology is symmetric**: the group in Maslov grading `d` and Alexander
multi-grading `s` is isomorphic to that in Maslov grading `d - 2 ∑ s` and multi-grading `-s`, for
every grid diagram, all sign assignments and all choices of one column on each component. -/
theorem nonempty_addEquiv_neg (G : Diagram n) (S S' : SignAssignment n)
    (u u' : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d e : ℤ) (s : G.Component → ℚ)
    (he : (e : ℚ) = 2 * ∑ c, s c) :
    Nonempty (hatLinkHomology G S u d s ≃+ hatLinkHomology G S' u' (d - e) (-s)) := by
  let ε : G.Component ≃ Fin (Fintype.card G.Component) := Fintype.equivFin _
  let εD : G.halfTurn.Component ≃ Fin (Fintype.card G.Component) :=
    (halfTurnComponent G).symm.trans ε
  let εT : G.transpose.Component ≃ Fin (Fintype.card G.Component) :=
    (swapComponent G.halfTurn).symm.trans εD
  have hcomp : ∀ k, ε (G.comp (u'.1 (ε.symm k))) = k := fun k => by
    rw [u'.2, Equiv.apply_symm_apply]
  have hεD : ∀ i, εD (G.halfTurn.comp (G.O i)) = ε (G.comp i) := fun i => by
    simp only [εD, Equiv.trans_apply, ← halfTurnComponent_comp, Equiv.symm_apply_apply]
  have hεT : ∀ i, εT (G.transpose.comp (G.O i)) = ε (G.comp i) := fun i => by
    rw [← hεD]
    exact congrArg εD ((swapComponent G.halfTurn).symm_apply_apply (G.halfTurn.comp (G.O i)))
  let m : Fin (Fintype.card G.Component) → Fin n := fun k => u'.1 (ε.symm k)
  have hm : G.comp ∘ m = ε.symm := funext fun k => u'.2 _
  obtain ⟨K, hK⟩ := G.exists_presentsAt (start := m) (hm ▸ ε.symm.bijective)
  let uD : {u : G.halfTurn.Component → Fin n // ∀ c, G.halfTurn.comp (u c) = c} :=
    ⟨fun c => G.O (m (εD c)), fun c => εD.injective (by rw [hεD, hcomp])⟩
  let uT : {u : G.transpose.Component → Fin n // ∀ c, G.transpose.comp (u c) = c} :=
    ⟨fun c => G.O (m (εT c)), fun c => εT.injective (by rw [hεT, hcomp])⟩
  obtain ⟨φ₁⟩ := nonempty_hatLinkHomology_addEquiv_of_presentsAt K G G.halfTurn m
    (fun k => G.O (m k)) hK hK.halfTurn ε hcomp εD (fun k => by rw [hεD, hcomp]) S S u uD d
    (fun k => s (ε.symm k))
  obtain ⟨φ₂⟩ := nonempty_addEquiv_swapMarks G.halfTurn S uD uT d e
    (fun c => s (ε.symm (εD c))) (he.trans (congrArg (2 * ·) ((εD.trans ε.symm).sum_comp s).symm))
  obtain ⟨φ₃⟩ := (minusHatEquiv_transpose (k := ℤ) G m ε εT hεT (S'.isSignFunction ℤ)
    (S.isSignFunction ℤ)).2 (d - e) fun k => -s (ε.symm k)
  have himg : univ.image m = univ.image u'.1 := by
    ext i
    simp only [mem_image, mem_univ, true_and, m]
    exact (ε.symm.surjective.exists (p := fun c => u'.1 c = i)).symm
  have himg' : (univ.image fun k => G.O (m k)) = univ.image uT.1 := by
    ext i
    simp only [mem_image, mem_univ, true_and, uT]
    exact εT.surjective.exists (p := fun k => G.O (m k) = i)
  have h₁ : (fun c => s (ε.symm (ε c))) = s := funext fun c => by rw [ε.symm_apply_apply]
  have h₃ : (fun c => -s (ε.symm (ε c))) = -s := funext fun c => by
    rw [ε.symm_apply_apply, Pi.neg_apply]
  rw [h₁] at φ₁
  rw [h₃, himg] at φ₃
  change _ ≃+ G.transpose.gridHomology ℤ S.sign (univ.image fun k => G.O (m k)) _ _ at φ₃
  rw [himg'] at φ₃
  exact ⟨φ₁.trans (φ₂.trans φ₃.symm)⟩

/-- The entries of a multi-grading in which the homology is not zero add up to an integer. -/
theorem exists_int_of_nontrivial (G : Diagram n) (S : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℤ) (s : G.Component → ℚ)
    (h : Nontrivial (hatLinkHomology G S u d s)) : ∃ e : ℤ, (e : ℚ) = ∑ c, s c := by
  obtain ⟨x, -, rfl⟩ := G.exists_state_of_nontrivial_gridHomology ℤ (S.isSignFunction ℤ)
    (univ.image u.1) (fun c => ⟨u.1 c, mem_image_of_mem _ (mem_univ c), u.2 c⟩) d s h
  exact ⟨_, G.totalAlexander_cast x⟩

/-- **Reversal of the orientation.**  Exchanging the decorations of a diagram reverses the link that
it presents; the hat link Floer homology stays the same. -/
theorem nonempty_addEquiv_reverse (G : Diagram n) (S S' : SignAssignment n)
    (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c})
    (u' : {u : (swapMarks G).Component → Fin n // ∀ c, (swapMarks G).comp (u c) = c}) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (hatLinkHomology G S u d s ≃+
      hatLinkHomology (swapMarks G) S' u' d fun c => s ((swapComponent G).symm c)) := by
  have hsum : ∑ c, s ((swapComponent G).symm c) = ∑ c, s c := (swapComponent G).symm.sum_comp s
  by_cases h : ∃ e : ℤ, (e : ℚ) = ∑ c, s c
  · obtain ⟨e, he⟩ := h
    obtain ⟨φ₁⟩ := nonempty_addEquiv_swapMarks G S u u' d (2 * e) s (by rw [← he]; push_cast; rfl)
    obtain ⟨φ₂⟩ := nonempty_addEquiv_neg (swapMarks G) S S' u' u' (d - 2 * e) (-(2 * e))
      (fun c => -s ((swapComponent G).symm c)) (by
        rw [sum_neg_distrib, hsum, ← he]
        push_cast
        ring)
    have h₁ : d - 2 * e - -(2 * e) = d := by ring
    have h₂ : (-fun c => -s ((swapComponent G).symm c)) = fun c => s ((swapComponent G).symm c) :=
      funext fun c => neg_neg _
    rw [h₁, h₂] at φ₂
    exact ⟨φ₁.trans φ₂⟩
  · have h₁ : Subsingleton (hatLinkHomology G S u d s) := by
      by_contra h'
      exact h (exists_int_of_nontrivial G S u d s (not_subsingleton_iff_nontrivial.1 h'))
    have h₂ : Subsingleton (hatLinkHomology (swapMarks G) S' u' d
        fun c => s ((swapComponent G).symm c)) := by
      by_contra h'
      obtain ⟨e, he⟩ := exists_int_of_nontrivial _ S' u' d _ (not_subsingleton_iff_nontrivial.1 h')
      exact h ⟨e, he.trans hsum⟩
    exact nonempty_addEquiv_of_subsingleton h₁ h₂

/-- **The conjugation symmetry** of hat knot Floer homology, with integer coefficients: the group
in Maslov grading `d` and Alexander grading `i` is isomorphic to that in Maslov grading `d - 2 i`
and Alexander grading `-i`. -/
theorem nonempty_hatHomology_addEquiv_neg (G : Diagram n) (S S' : SignAssignment n)
    (u u' : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (d : ℚ) (i : ℤ) :
    Nonempty (hatHomology G S u d i ≃+ hatHomology G S' u' (d - 2 * i) (-i)) := by
  let σ : {p : ℤ × (G.Component → ℚ) //
        (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 = d ∧ ∑ c, p.2 c = (i : ℚ)} ≃
      {p : ℤ × (G.Component → ℚ) // (p.1 : ℚ) + ((Fintype.card G.Component : ℚ) - 1) / 2 =
        d - 2 * i ∧ ∑ c, p.2 c = ((-i : ℤ) : ℚ)} :=
    { toFun := fun p => ⟨(p.1.1 - 2 * i, -p.1.2), by
        obtain ⟨p, h₁, h₂⟩ := p
        simp only [Pi.neg_apply, sum_neg_distrib, h₂]
        push_cast
        exact ⟨by linarith, rfl⟩⟩
      invFun := fun p => ⟨(p.1.1 - -(2 * i), -p.1.2), by
        obtain ⟨p, h₁, h₂⟩ := p
        simp only [Pi.neg_apply, sum_neg_distrib, h₂]
        push_cast
        exact ⟨by linarith, neg_neg _⟩⟩
      left_inv := fun p => Subtype.ext (Prod.ext (by simp) (neg_neg _))
      right_inv := fun p => Subtype.ext (Prod.ext (by simp) (neg_neg _)) }
  refine ⟨(DirectSum.equivCongrLeft σ).trans (DFinsupp.mapRange.addEquiv fun p =>
    (nonempty_addEquiv_neg G S' S u' u p.1.1 (-(2 * i)) p.1.2 ?_).some.symm)⟩
  rw [p.2.2]
  push_cast
  ring

end Checks.LinkFloer
