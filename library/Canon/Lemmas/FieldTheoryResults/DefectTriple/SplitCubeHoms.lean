/-
Morphisms from unions of split cubes to one piece.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreConfigurations
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CollarInCube
import Canon.Lemmas.FieldTheoryResults.DefectTriple.DefectPieces
import Canon.Lemmas.ChainFactorization.CubeUnions

/-!
# Morphisms from unions of split cubes to one piece

The morphisms from a formal union of split cubes, plain or marked, to one piece are the
embeddings of the union of the cubes that keep the marked subsets.  Into one marked cube these
are the embeddings of marked unions, so restriction to the plain and to the marked cubes is a
homotopy equivalence.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitCubes M`, `onePiece X`: the formal unions.
* `FieldTheoryResults.DefectTriple.splitCubesHom`: the morphisms as embeddings of a union of cubes.
* `FieldTheoryResults.DefectTriple.exists_homotopyEquiv_restrict_splitCubes`: the product decomposition.
-/

open CategoryTheory Topology Set FactorizationHomology ChainFactorization InfinityCat
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ}

/-- The formal union of split cubes with the marks of a union of cubes. -/
abbrev splitCubes (M : MarkedCubes d n) : DefectUnion d n :=
  ⟨M.card, fun i => DefectPiece.cube d n (M.marked i) true⟩

/-- The formal union of one piece. -/
abbrev onePiece (X : DefectPiece d n) : DefectUnion d n :=
  ⟨1, fun _ => X⟩

/-- A morphism of pieces as one of formal unions. -/
def onePieceHom {X Y : DefectPiece d n} (v : X ⟶ Y) : onePiece X ⟶ onePiece Y :=
  ⟨fun _ => ⟨0, v⟩, fun _ _ e => Sigma.ext (Subsingleton.elim (α := Fin 1) _ _)
    (heq_of_eq (DefectPiece.injective_map v (eq_of_heq (Sigma.mk.inj e).2)))⟩

variable (M : MarkedCubes d n) (X : DefectPiece d n)

/-- The embeddings of a union of cubes in a piece that keep the marked subsets. -/
abbrev MarkedEmbeddings : Set (Emb1 (Sum.inl M.card : Piece n) X.piece) :=
  {ε | (∀ p, ε.map p ∈ X.sub ↔ p ∈ M.submanifold) ∧
    ∀ p ∈ M.submanifold, ∀ t : I,
      MapsTo ((ε.path (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (axis d n) (axis d n)}

/-- The cubes one by one. -/
abbrev singleCubes (k : ℕ) : (Σ _ : Fin k, Fin 1) ≃ Fin k :=
  Equiv.sigmaUnique (Fin k) fun _ => Fin 1

variable {M X}

/-- The cubes of a morphism to one piece are disjoint. -/
theorem disjoint_range_parts (f : splitCubes M ⟶ onePiece X) (i j : Fin M.card) (h : i ≠ j) :
    Disjoint (range (f.1 i).2.1.map) (range (f.1 j).2.1.map) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  exact h (congrArg Sigma.fst (f.2 (a₁ := ⟨i, p⟩) (a₂ := ⟨j, q⟩)
    (Sigma.ext (Subsingleton.elim (α := Fin 1) _ _) (heq_of_eq hq.symm))))

/-- The embedding of the union of cubes of a morphism. -/
def gluedEmb (f : splitCubes M ⟶ onePiece X) : Emb1 (Sum.inl M.card : Piece n) X.piece :=
  Emb1.glueCubes (singleCubes M.card) (fun i => (f.1 i).2.1) (disjoint_range_parts f)

/-- The glued embedding on one cube. -/
theorem gluedEmb_comp_inclCubes (f : splitCubes M ⟶ onePiece X) (i : Fin M.card) :
    (gluedEmb f).comp (Emb1.inclCubes (singleCubes M.card) i) = (f.1 i).2.1 :=
  Emb1.glueCubes_comp_inclCubes _ _ (disjoint_range_parts f) i

/-- The glued embedding keeps the marked subsets. -/
theorem gluedEmb_mem (f : splitCubes M ⟶ onePiece X) : gluedEmb f ∈ MarkedEmbeddings M X :=
  ⟨fun p => (f.1 p.1).2.2.1 (default, p.2),
    fun p hp t => (f.1 p.1).2.2.2.1 (default, p.2) hp t⟩

/-- The cubes of an embedding that keeps the marked subsets are morphisms of pieces. -/
theorem isAdmissible_part (hX : X.split = true → ∀ i, M.marked i = X.marked)
    (ε : MarkedEmbeddings M X) (i : Fin M.card) :
    DefectPiece.IsAdmissible (DefectPiece.cube d n (M.marked i) true) X
      (ε.1.comp (Emb1.inclCubes (singleCubes M.card) i)) :=
  ⟨fun p => ε.2.1 (i, p.2), fun p hp t v hv => by
      rw [Emb1.comp_path_apply]
      exact ε.2.2 (i, p.2) hp t hv,
    fun h => ⟨rfl, hX h i⟩⟩

variable (M X) in
/-- **Morphisms from split cubes to one piece are embeddings keeping the marked subsets.** -/
def splitCubesHom (hX : X.split = true → ∀ i, M.marked i = X.marked) :
    (splitCubes M ⟶ onePiece X) ≃ₜ MarkedEmbeddings M X where
  toFun f := ⟨gluedEmb f, gluedEmb_mem f⟩
  invFun ε := ⟨fun i => ⟨0, ⟨_, isAdmissible_part hX ε i⟩⟩, by
    rintro ⟨i, c, y⟩ ⟨j, c', y'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ε.1.injective_map (eq_of_heq (Sigma.mk.inj h).2))
    obtain rfl := Subsingleton.elim (α := Fin 1) c c'
    rfl⟩
  left_inv f := Subtype.ext (funext fun i => Sigma.ext (Subsingleton.elim (α := Fin 1) _ _)
    (heq_of_eq (Subtype.ext (gluedEmb_comp_inclCubes f i))))
  right_inv ε := Subtype.ext
    
    (Emb1.eq_glueCubes (singleCubes M.card) _ (fun i j h => Set.disjoint_left.2 fun x hx hy => by
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact h (congrArg Prod.fst (ε.1.injective_map hq)).symm) ε.1 fun _ => rfl).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Emb1.continuous_glueCubes _ _
      (fun f => disjoint_range_parts f) fun i => ?_) _
    have h : Continuous fun q : Σ _ : Fin 1, (DefectPiece.cube d n (M.marked i) true ⟶ X) =>
        q.2.1 := continuous_sigma fun _ => continuous_subtype_val
    exact h.comp ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_sigmaMk.comp ?_) _
    exact (((Emb1.continuous_comp _ _ _).comp
      (continuous_subtype_val.prodMk continuous_const))).subtype_mk _

/-- Composition with a morphism of pieces composes the embeddings. -/
theorem gluedEmb_comp (f : splitCubes M ⟶ onePiece X) {Y : DefectPiece d n} (v : X ⟶ Y) :
    gluedEmb (f ≫ onePieceHom v) = v.1.comp (gluedEmb f) :=
  (Emb1.eq_glueCubes _ _ (disjoint_range_parts (f ≫ onePieceHom v))
    (v.1.comp (gluedEmb f)) fun i => (Emb1.comp_assoc v.1 (gluedEmb f) _).trans
      (congrArg v.1.comp (gluedEmb_comp_inclCubes f i))).symm

/-! ### The plain and the marked cubes -/

section Parts

variable {l : Bool → ℕ} (τ : (Σ b, Fin (l b)) ≃ Fin M.card)

/-- The plain or the marked cubes of a numbered decomposition. -/
abbrev markPart (b : Bool) : MarkedCubes d n :=
  ⟨l b, fun c => M.marked (τ ⟨b, c⟩)⟩

/-- The numberings of the two parts are injective. -/
theorem injective_markPart (b : Bool) : Function.Injective fun c : Fin (l b) => τ ⟨b, c⟩ :=
  τ.injective.comp sigma_mk_injective

/-- The inclusion of the plain or of the marked cubes. -/
def partIncl (b : Bool) : splitCubes (markPart τ b) ⟶ splitCubes M :=
  FormalUnion.incl (injective_markPart τ b)

variable (hτ : ∀ p, M.marked (τ p) = p.1)

include hτ in
/-- **Plain and marked split cubes in one marked cube are independent up to homotopy.** -/
theorem exists_homotopyEquiv_restrict_splitCubes :
    ∃ E : ContinuousMap.HomotopyEquiv (splitCubes M ⟶ onePiece (DefectPiece.cube d n true false))
        ((splitCubes (markPart τ false) ⟶ onePiece (DefectPiece.cube d n true false)) ×
          (splitCubes (markPart τ true) ⟶ onePiece (DefectPiece.cube d n true false))),
      ∀ f, E.toFun f = (partIncl τ false ≫ f, partIncl τ true ≫ f) := by
  have hX : ∀ N : MarkedCubes d n, (DefectPiece.cube d n true false).split = true →
      ∀ i, N.marked i = (DefectPiece.cube d n true false).marked :=
    fun _ h => absurd h Bool.false_ne_true
  let J : ∀ N : MarkedCubes d n, (splitCubes N ⟶ onePiece (DefectPiece.cube d n true false)) ≃ₜ
      (N ⟶ markedOne d n) := fun N => splitCubesHom N (DefectPiece.cube d n true false) (hX N)
  obtain ⟨R, hR⟩ := exists_homotopyEquiv_restrict (t := markedOne d n)
    (inl := MarkedCubes.inclOf (M := markPart τ) τ (fun _ _ => rfl) false)
    (inr := MarkedCubes.inclOf (M := markPart τ) τ (fun _ _ => rfl) true)
    (((Equiv.sumEquivSigmaBool (Fin (l false)) (Fin (l true))).trans
      (Equiv.sigmaCongrRight fun | false => Equiv.refl _ | true => Equiv.refl _)).trans τ)
    (fun _ => rfl) (fun _ => rfl) fun i j => by
      change M.marked (τ ⟨false, i⟩) ≠ M.marked (τ ⟨true, j⟩)
      rw [hτ, hτ]
      exact Bool.false_ne_true
  refine ⟨((J M).toHomotopyEquiv.trans R).trans
    ((J _).toHomotopyEquiv.prodCongr (J _).toHomotopyEquiv).symm, fun f => ?_⟩
  change ((J (markPart τ false)).symm (R.toFun (J M f)).1,
    (J (markPart τ true)).symm (R.toFun (J M f)).2) = _
  rw [hR]
  exact Prod.ext ((Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl))
    ((Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl))

end Parts

end FieldTheoryResults.DefectTriple

end
