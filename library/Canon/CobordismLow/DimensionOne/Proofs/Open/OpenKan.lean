import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields

/-!
# The spaces of open bordisms are Kan complexes

Horns of framed families without compact pieces are filled along the retraction of the simplex
onto the horn: each member of the filler is a member of a face, so it has no compact piece.

## Main results

* `CobordismLow.DimensionOne.kanComplex_openBord`
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism

namespace CobordismLow.DimensionOne

/-- Parameters with the same member have equal members. -/
theorem memberAt_eq_of_sameMember {m l l' : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k l}
    {s : Canon.TopologicalSimplex l} {σ' : BordismFamily 1 m k l'}
    {s' : Canon.TopologicalSimplex l'} (h : σ.SameMember s σ' s') :
    memberAt σ s = memberAt σ' s' :=
  Set.ext fun e ↦ h.mem_total_iff e

/-- A family each of whose members is one of a family without compact pieces has none. -/
theorem HasNoCompactPiece.of_sameMember {m l : ℕ} {k : Fin 1 → ℕ} {σ : BordismFamily 1 m k l}
    (h : ∀ s, ∃ (l' : ℕ) (σ' : BordismFamily 1 m k l') (s' : Canon.TopologicalSimplex l'),
      σ.SameMember s σ' s' ∧ HasNoCompactPiece σ') :
    HasNoCompactPiece σ := by
  intro s
  obtain ⟨l', σ', s', hs, hσ'⟩ := h s
  rw [memberAt_eq_of_sameMember hs]
  exact hσ' s'

/-- The values of the open bordisms are Kan complexes. -/
instance kanComplex_openBord (d : Index) : SSet.KanComplex (openBord.obj d) := by
  let A : Canon.SegalGamma × (Canon.MultiSimplex 1)ᵒᵖ :=
    (HigherCat.Bridge.toCanonGamma.obj d.1, d.2)
  refine SSet.KanComplex.iff.2 fun l i f hf ↦ ?_
  let s : {j // j ≠ i} →
      StructuredFamily (framingStructure 1) A.1.card (fun i ↦ (A.2.unop i).len) ⦋l⦌ := fun j ↦
    (SSet.yonedaEquiv (f j.1 j.2)).1
  have hs : ∀ j k a b, Canon.TopologicalSimplex.map (SimplexCategory.δ j.1) a =
      Canon.TopologicalSimplex.map (SimplexCategory.δ k.1) b → (s j).SameMember a (s k) b :=
    Canon.horn_face_agree hf (fun x a y b ↦ StructuredFamily.SameMember x.1 a y.1 b)
      (fun _ _ ↦ ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩)
      (fun _ _ _ _ ↦ .symm)
      fun q _ x x' g g' he c ↦ by
        have he' : StructuredFamily.reindex x.1 some (fun _ ↦ OrderHom.id) g =
            StructuredFamily.reindex x'.1 some (fun _ ↦ OrderHom.id) g' :=
          congrArg Subtype.val he
        exact (StructuredFamily.sameMember_reindex x.1 g c).symm.trans
          (he' ▸ StructuredFamily.sameMember_reindex x'.1 g' c)
  obtain ⟨C, r, hC, hcov, hface, hov⟩ := Canon.TopologicalSimplex.exists_hornRetraction i
  obtain ⟨τ, hτ⟩ := BordismFamily.exists_glue hC hcov r (fun j ↦ (s j).family)
    fun j k x h h' ↦ (hs j k _ _ (hov j k x h h')).1
  obtain ⟨φ, hφ⟩ := StructuredFamily.exists_glue (b := ⦋l + 1⦌) (D := frameType 1 1) hC hcov r
    (fun j ↦ ⟨(s j).family, Framing.toTangentField (s j).str⟩) τ hτ
    fun j k x h h' e ↦ (hs j k _ _ (hov j k x h h')).2 e
  have := isIso_ofFraming 1
  obtain ⟨F, hF⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso (((ofFraming 1).app A).app (op ⦋l + 1⦌)))).2
      (⟨τ, φ⟩ : StructuredFamily (fieldStructure (frameType 1 1)) A.1.card
        (fun i ↦ (A.2.unop i).len) ⦋l + 1⦌)
  obtain rfl : F.family = τ := congrArg Sigma.fst hF
  have hopen : HasNoCompactPiece F.family := HasNoCompactPiece.of_sameMember fun x ↦ by
    obtain ⟨j, hj⟩ := hcov x
    exact ⟨l, (s j).family, r j ⟨x, hj⟩, hτ j ⟨x, hj⟩,
      (SSet.yonedaEquiv (f j.1 j.2)).2⟩
  refine ⟨SSet.yonedaEquiv.symm (⟨F, hopen⟩ : (openBord.obj d) _⦋l + 1⦌),
    fun j hj ↦ SSet.yonedaEquiv.injective ?_⟩
  refine (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_
  refine (congrArg _ (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_
  refine Subtype.ext (StructuredFamily.eq_of_sameMember (y := s ⟨j, hj⟩) fun u ↦ ?_)
  obtain ⟨hu, hr⟩ := hface ⟨j, hj⟩ u
  have hmem := hτ ⟨j, hj⟩ ⟨_, hu⟩
  rw [hr] at hmem
  refine (StructuredFamily.sameMember_reindex F (SimplexCategory.δ j) u).trans
    ⟨hmem, fun e he he' ↦ ?_⟩
  have he₁ : (e, r ⟨j, hj⟩ ⟨_, hu⟩) ∈ (s ⟨j, hj⟩).family.total := hr.symm ▸ he'
  have hv := hφ ⟨j, hj⟩ ⟨_, hu⟩ e he he₁
  obtain rfl : Framing.toTangentField F.str = φ := eq_of_heq (Sigma.ext_iff.1 hF).2
  refine hv.trans ?_
  change (s ⟨j, hj⟩).str.vec _ = (s ⟨j, hj⟩).str.vec _
  exact congrArg (s ⟨j, hj⟩).str.vec (Subtype.ext (Prod.ext rfl hr))

end CobordismLow.DimensionOne
