import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentNerve.Evaluation
import Canon.HigherFusion.Condensation.Proofs.Locality.CoherentInvariance
import Canon.Lemmas.Checks.Proofs.HigherCatDuals.Completion
import Canon.Lemmas.HigherCat.LevelComponents

/-!
# Completions extend along Dwyer–Kan equivalences

Homotopy coherent transformations into complete spaces do not see Dwyer–Kan equivalences in the
source.  So a completion of an n-fold Segal space extends along a Dwyer–Kan equivalence to another
one, after a weak equivalence of the completion, and the extension is a completion again.  So any
two completions of one n-fold Segal space are equivalent.

## Main results

* `HigherCat.IsDwyerKanEquivalence.isWeakEquivalence_precomp`
* `HigherCat.IsCompletion.exists_extension`
* `HigherCat.IsCompletion.exists_common_target`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ} {A A' C D : NUpleSimplicialSpace.{u} n}

/-- Restriction along a Dwyer–Kan equivalence of n-fold Segal spaces is a weak homotopy equivalence
of coherent transformations into complete ones. -/
theorem IsDwyerKanEquivalence.isWeakEquivalence_precomp {f : A ⟶ A'} (hf : IsDwyerKanEquivalence f)
    (hA : IsNFoldSegal A) (hA' : IsNFoldSegal A') (hD : IsCompleteNFoldSegal D) :
    IsWeakEquivalence (coherentNat.precomp f D) := by
  cases n with
  | zero =>
    refine Bridge.isWeakEquivalence_precomp (fun K => ?_) fun K => hD.2.1 K.unop
    obtain rfl : K = op (zeroIndex 0) := congrArg op (Subsingleton.elim _ _)
    exact hf
  | succ n =>
    exact HigherFusion.Condensation.isWeakEquivalence_precomp_of_isDwyerKanEquivalence hf hA hA' hD

/-- The product of a simplicial set with a point projects to it by an isomorphism. -/
instance isIso_fst_stdSimplex_zero (X : SSet.{u}) : IsIso (fst X (Δ[0] : SSet.{u})) :=
  ⟨lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    lift_fst _ _⟩

/-- The product of a diagram with a point is the diagram. -/
noncomputable def tensorPointIso (A : NUpleSimplicialSpace.{u} n) : A ⋙ tensorRight Δ[0] ≅ A :=
  NatIso.ofComponents (fun K => asIso (fst (A.obj K) Δ[0])) fun f => whiskerRight_fst (A.map f) _

/-- Whether restriction along a map is a weak homotopy equivalence of coherent transformations
depends only on the component of the map. -/
theorem isWeakEquivalence_precomp_iff_of_π₀_eq {Z : NUpleSimplicialSpace.{u} n}
    (kZ : ∀ K, SSet.KanComplex (Z.obj K)) {v w : (Canon.mapSpace A D) _⦋0⦌}
    (h : SSet.π₀.mk v = SSet.π₀.mk w) :
    IsWeakEquivalence (coherentNat.precomp (F' := A ⋙ tensorRight Δ[0]) v Z) ↔
      IsWeakEquivalence (coherentNat.precomp (F' := A ⋙ tensorRight Δ[0]) w Z) := by
  have key : ∀ {x : (Canon.mapSpace A D) _⦋0⦌} (H : (Canon.mapSpace A D) _⦋1⦌) (i : Fin 2),
      (Canon.mapSpace A D).δ i H = x →
      (IsWeakEquivalence (coherentNat.precomp (F' := A ⋙ tensorRight Δ[0]) x Z) ↔
        IsWeakEquivalence (coherentNat.precomp (F' := A ⋙ tensorRight Δ[1]) H Z)) := by
    rintro _ H i rfl
    let ε := Functor.whiskerLeft A
      ((tensoringRight SSet.{u}).map (SSet.stdSimplex.map (SimplexCategory.δ i)))
    have hi : IsWeakEquivalence (coherentNat.precomp ε Z) :=
      Bridge.isWeakEquivalence_precomp (fun K =>
        IsWeakEquivalence.of_comp_right (isWeakEquivalence_fst_stdSimplex_one (A.obj K)) (by
          refine (congrArg IsWeakEquivalence (whiskerLeft_fst _ _)).mpr ?_
          exact isWeakEquivalence_of_isIso (fst (A.obj K) (Δ[0] : SSet.{u})))) kZ
    have e : coherentNat.precomp (F' := A ⋙ tensorRight Δ[0]) ((Canon.mapSpace A D).δ i H) Z =
        coherentNat.precomp (F' := A ⋙ tensorRight Δ[1]) H Z ≫ coherentNat.precomp ε Z :=
      coherentNat.precomp_comp _ _ _
    rw [e]
    exact ⟨fun h => IsWeakEquivalence.of_comp_right hi h, fun h => h.comp hi⟩
  exact iff_of_eq (congrArg (SSet.π₀.lift
    (fun v : (Canon.mapSpace A D) _⦋0⦌ =>
      IsWeakEquivalence (coherentNat.precomp (F' := A ⋙ tensorRight Δ[0]) v Z))
    fun _ _ E => propext ((key E.edge 1 E.src_eq).trans (key E.edge 0 E.tgt_eq).symm)) h)

/-- **Completions extend along Dwyer–Kan equivalences.**  Let `f : A ⟶ A'` be a Dwyer–Kan
equivalence of n-fold Segal spaces of Kan complexes and `c : A ⟶ C` a completion.  Then `C` maps
by a weak homotopy equivalence at every level to a completion of `A'`, compatibly with the maps from
`A` up to homotopy. -/
theorem IsCompletion.exists_extension {f : A ⟶ A'} (hf : IsDwyerKanEquivalence f) {c : A ⟶ C}
    (hc : IsCompletion c) (hA' : IsNFoldSegal A') (kA' : ∀ K, SSet.KanComplex (A'.obj K)) :
    ∃ (C' : NUpleSimplicialSpace.{u} n) (e : C ⟶ C') (c' : A' ⟶ C'),
      (∀ K, IsWeakEquivalence (e.app K)) ∧ IsCompletion c' ∧ ∀ K (a : (A.obj K) _⦋0⦌),
        SSet.π₀.mk (((f ≫ c').app K).app _ a) = SSet.π₀.mk (((c ≫ e).app K).app _ a) := by
  obtain ⟨C', e, he, fC'⟩ := HigherFusion.Condensation.exists_isCompletion_of_kan hc.2.1.1
    fun K => hc.2.1.2.1 K.unop
  have he' := he.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hc.2.1 he.2.1
  obtain ⟨q, hq⟩ := ((HigherFusion.Condensation.isWeakEquivalence_coherentNat_precomp_iff f
    fC').1 (hf.isWeakEquivalence_precomp hc.1 hA' he.2.1)).bijective_mapπ₀.2
      (SSet.π₀.mk ((tensorPointIso A).hom ≫ c ≫ e))
  obtain ⟨φ, rfl⟩ := q.mk_surjective
  refine ⟨C', e, (tensorPointIso A').inv ≫ φ, he', ?_, fun K a => ?_⟩
  swap
  · have h := congrArg (SSet.mapπ₀ (CobordismGeneral.Models.evalMaps A C' K a)) hq
    have e₁ : Canon.mapSpace.ofHom ((tensorPointIso A').inv ≫ φ) = φ :=
      (tensorPointIso A').hom_inv_id_assoc φ
    rw [← SSet.mapπ₀_comp_apply, CobordismGeneral.Models.precomp_comp_evalMaps, SSet.mapπ₀_mk,
      ← e₁, CobordismGeneral.Models.evalMaps_ofHom] at h
    exact h.trans (congrArg SSet.π₀.mk (CobordismGeneral.Models.evalMaps_ofHom (c ≫ e) K a))
  refine (Checks.HigherCatDuals.isCompletion_iff_universal _ hA' kA' he.2.1).2 fun Z hZ => ?_
  have kZ : ∀ K, SSet.KanComplex (Z.obj K) := fun K => hZ.2.1 K.unop
  have h₀ : IsWeakEquivalence (coherentNat.precomp ((tensorPointIso A).hom ≫ c ≫ e) Z) := by
    rw [coherentNat.precomp_comp, coherentNat.precomp_comp]
    exact ((Bridge.isWeakEquivalence_precomp he' kZ).comp
      (hc.2.2.isWeakEquivalence_precomp hc.1 hc.2.1.1 hZ)).comp
        (Bridge.isWeakEquivalence_precomp (fun K => isWeakEquivalence_of_isIso _) kZ)
  have key : ∀ ψ : A' ⋙ tensorRight Δ[0] ⟶ C',
      IsWeakEquivalence (coherentNat.precomp (Functor.whiskerRight f (tensorRight Δ[0]) ≫ ψ) Z) →
        IsWeakEquivalence (coherentNat.precomp ((tensorPointIso A').inv ≫ ψ) Z) := fun ψ h => by
    have w : (tensorPointIso A).inv ≫ Functor.whiskerRight f (tensorRight Δ[0]) =
        f ≫ (tensorPointIso A').inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2
        (NatTrans.ext (funext fun K => whiskerRight_fst (f.app K) _))).trans (Category.assoc _ _ _))
    have h₁ := h.comp (Bridge.isWeakEquivalence_precomp (α := (tensorPointIso A).inv)
      (fun K => isWeakEquivalence_of_isIso _) kZ)
    rw [← coherentNat.precomp_comp, ← Category.assoc, w, Category.assoc,
      coherentNat.precomp_comp] at h₁
    exact .of_comp_right (hf.isWeakEquivalence_precomp hc.1 hA' hZ) h₁
  exact key φ ((isWeakEquivalence_precomp_iff_of_π₀_eq kZ hq).2 h₀)

/-- **Completions are unique up to equivalence.**  Any two completions of an n-fold Segal space map
to a third complete n-fold Segal space by weak homotopy equivalences at every level, compatibly with
the maps from the completed space up to homotopy. -/
theorem IsCompletion.exists_common_target {c : A ⟶ C} {c' : A ⟶ D} (hc : IsCompletion c)
    (hc' : IsCompletion c') : ∃ (Z : NUpleSimplicialSpace.{u} n) (e : C ⟶ Z) (e' : D ⟶ Z),
      IsCompleteNFoldSegal Z ∧ (∀ K, IsWeakEquivalence (e.app K)) ∧
        (∀ K, IsWeakEquivalence (e'.app K)) ∧ ∀ K (a : (A.obj K) _⦋0⦌),
          SSet.π₀.mk (((c ≫ e).app K).app _ a) = SSet.π₀.mk (((c' ≫ e').app K).app _ a) := by
  obtain ⟨Z, e', e, he', he, h⟩ := hc'.exists_extension hc.2.2 hc.2.1.1 fun K => hc.2.1.2.1 K.unop
  exact ⟨Z, e, e', he.2.1,
    he.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hc.2.1 he.2.1, he', h⟩

end HigherCat
