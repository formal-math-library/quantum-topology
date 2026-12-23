/-
The universal representation ring of a group presented by positive words.
-/
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Canon.Lemmas.CharacterVariety.SurfaceGroup.PresentedRepRing

/-!
# The universal representation ring of a positive presentation

Sikora constructs the universal representation ring of a group from a presentation whose relators
are words in the generators alone, without inverses: it is the ring of polynomials in the entries
of one matrix for each generator, modulo the equations which say that these matrices have
determinant `1` and that the product of the matrices along every relator is the identity.  This
file proves that `CharacterVariety.RepRing` is that ring, for `2 × 2` matrices and every such
presentation, and that every group has one.

## Main results

* `Checks.Characters.exists_algEquiv_wordEquations`: the isomorphism with the ring of a
  presentation by positive words.
* `Checks.Characters.exists_mulEquiv_positivePresentation`: every group has a presentation by
  positive words.
-/

open Matrix CharacterVariety

noncomputable section

namespace Checks.Characters

section Ring

variable (k : Type*) [CommRing k] {α : Type*}

/-- The product of the generic matrices of the letters of a word. -/
def wordMatrix (w : List α) : Matrix (Fin 2) (Fin 2) (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  (w.map (generatorMatrix k)).prod

/-- The equations of a presentation by positive words: the determinants of the generic matrices
are `1` and the products of the generic matrices along the relators are the identity. -/
def wordEquations (rels : Set (List α)) : Set (MvPolynomial (α × Fin 2 × Fin 2) k) :=
  (Set.range fun a : α => (generatorMatrix k a).det - 1) ∪
    {p | ∃ w ∈ rels, ∃ i j, p = (wordMatrix k w - 1) i j}

/-- A positive word as an element of the free group. -/
def wordElement (w : List α) : FreeGroup α :=
  FreeGroup.mk (w.map fun a => (a, true))

/-- A positive word is reduced. -/
theorem toWord_wordElement [DecidableEq α] (w : List α) :
    (wordElement w).toWord = w.map fun a => (a, true) := by
  rw [wordElement, FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq ((List.isChain_map _).2
    (List.Pairwise.isChain (List.pairwise_of_forall fun _ _ _ => rfl)))

/-- The matrix of a positive word is the product of the generic matrices of its letters. -/
theorem relatorMatrix_wordElement [DecidableEq α] (w : List α) :
    relatorMatrix k (wordElement w) = wordMatrix k w := by
  rw [relatorMatrix, toWord_wordElement, List.map_map, wordMatrix]
  rfl

/-- The equations of a presentation, for positive words. -/
theorem presentedRelations_image_wordElement [DecidableEq α] (rels : Set (List α)) :
    presentedRelations k (wordElement '' rels) = wordEquations k rels := by
  simp only [presentedRelations, wordEquations, Set.exists_mem_image, relatorMatrix_wordElement]

/-- An isomorphism of groups gives an isomorphism of the universal representation rings, which
carries universal matrices to universal matrices. -/
theorem exists_algEquiv_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    ∃ f : RepRing k G ≃ₐ[k] RepRing k H,
      ∀ g i j, f (RepRing.univMatrix k G g i j) = RepRing.univMatrix k H (e g) i j := by
  refine ⟨AlgEquiv.ofAlgHom (RepRing.map k e.toMonoidHom) (RepRing.map k e.symm.toMonoidHom) ?_ ?_,
    fun g i j => congrFun (congrFun (RepRing.map_map_univMatrix k e.toMonoidHom g) i) j⟩
  · rw [← RepRing.map_comp, ← RepRing.map_id]
    exact congrArg _ (MonoidHom.ext e.apply_symm_apply)
  · rw [← RepRing.map_comp, ← RepRing.map_id]
    exact congrArg _ (MonoidHom.ext e.symm_apply_apply)

/-- **The explicit construction of the universal representation ring**: for a group presented by
positive words, `RepRing` is the polynomial ring in the entries of the generic matrices of the
generators modulo the equations of the presentation.  The entries of the universal matrix of a
generator correspond to the classes of the variables. -/
theorem exists_algEquiv_wordEquations {G : Type*} [Group G] (rels : Set (List α))
    (e : PresentedGroup (wordElement '' rels) ≃* G) :
    ∃ f : RepRing k G ≃ₐ[k]
        MvPolynomial (α × Fin 2 × Fin 2) k ⧸ Ideal.span (wordEquations k rels),
      ∀ a i j, f (RepRing.univMatrix k G (e (PresentedGroup.of a)) i j) =
        Ideal.Quotient.mk _ (MvPolynomial.X (a, i, j)) := by
  classical
  obtain ⟨f, hf⟩ := exists_algEquiv_of_mulEquiv k e.symm
  have h : ∀ a i j, RepRing.presentedEquiv k (wordElement '' rels)
      (RepRing.univMatrix k _ (PresentedGroup.of a) i j) =
        Ideal.Quotient.mk _ (MvPolynomial.X (a, i, j)) := fun a i j =>
    congrFun (congrFun ((RepRing.map_liftHom_univMatrix (k := k) (RepRing.presentedRep k _)
      (PresentedGroup.of a)).trans (RepRing.coe_presentedRep_of k _ a)) i) j
  refine ⟨(f.trans (RepRing.presentedEquiv k _)).trans (Ideal.quotientEquivAlgOfEq k
    (congrArg Ideal.span (presentedRelations_image_wordElement k rels))), fun a i j => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, hf, e.symm_apply_apply, h,
    Ideal.quotientEquivAlgOfEq_mk]

end Ring

/-- The class of a positive word in a presented group is the product of the classes of its
letters. -/
theorem mk_wordElement {α : Type*} (rels : Set (FreeGroup α)) (w : List α) :
    PresentedGroup.mk rels (wordElement w) = (w.map PresentedGroup.of).prod := by
  induction w with
  | nil => exact map_one _
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact map_mul (PresentedGroup.mk rels) (FreeGroup.of a) (wordElement w)

/-- **Every group has a presentation by positive words**, with all its elements as generators. -/
theorem exists_mulEquiv_positivePresentation (G : Type*) [Group G] :
    ∃ e : PresentedGroup (wordElement '' {w : List G | w.prod = 1}) ≃* G,
      ∀ g, e (PresentedGroup.of g) = g := by
  have hlift : ∀ w : List G, FreeGroup.lift (id : G → G) (wordElement w) = w.prod := fun w => by
    rw [wordElement, FreeGroup.lift_mk, List.map_map]
    exact congrArg List.prod (List.map_id w)
  have hrel : ∀ r ∈ wordElement '' {w : List G | w.prod = 1},
      FreeGroup.lift (id : G → G) r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hlift w).trans hw
  have hone : ∀ w : List G, w.prod = 1 → (w.map (PresentedGroup.of
      (rels := wordElement '' {w : List G | w.prod = 1}))).prod = 1 := fun w hw => by
    rw [← mk_wordElement]
    exact PresentedGroup.one_of_mem ⟨w, hw, rfl⟩
  have hinv : ∀ g : G, (PresentedGroup.of g : PresentedGroup (wordElement '' {w : List G |
      w.prod = 1})) * PresentedGroup.of g⁻¹ = 1 := fun g => by
    simpa using hone [g, g⁻¹] (by simp)
  let inv : G →* PresentedGroup (wordElement '' {w : List G | w.prod = 1}) :=
    MonoidHom.mk' PresentedGroup.of fun g h => by
      have h1 := hone [g, h, (g * h)⁻¹] (by simp)
      have h2 := hinv (g * h)
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_cons, List.prod_singleton, ← mul_assoc, ← h2] at h1
      exact (mul_right_cancel h1).symm
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hrel) inv
    (PresentedGroup.ext fun g => ?_) (MonoidHom.ext fun g => ?_), fun g => ?_⟩
  · exact congrArg inv (PresentedGroup.toGroup.of hrel)
  · exact PresentedGroup.toGroup.of hrel
  · exact PresentedGroup.toGroup.of hrel

end Checks.Characters

end
