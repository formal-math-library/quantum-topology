/-
Stacks present composites, from the product exterior of a row of clasps.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.Assembly
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleSwap

/-!
# Stacks present composites, from the exterior of a row of clasps

When the exterior of a row of clasps is `F_g × [-1, 1]`, parametrised on the top by its evident
map and on the bottom by its evident map after an exchange of the based loops, the cobordism dug
evidently from the clasps is that product, so stacks present composites.

## Main definitions

* `FiniteTypeFoundations.HasClaspProduct`.

## Main results

* `FiniteTypeFoundations.exists_claspInputs`,
  `FiniteTypeFoundations.stackPresents_of_claspProduct`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- The exterior of a row of `g` clasps is `F_g × [-1, 1]` between the evident maps of its dug
faces, that of the bottom after an exchange of the based loops. -/
abbrev HasClaspProduct (g : ℕ) : Prop :=
  ∃ H : standardSurface g ≃ₜ standardSurface g,
    (∀ x ∈ flatPart g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x) ∧
    H (surfaceBasepoint g) = surfaceBasepoint g ∧
    (∀ i : Fin g,
      (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
        (∀ s, P s = H (alphaLoop i s)) → P.Homotopic
          (((footApproach i false).trans (handleParallel i).symm).trans
            (footApproach i true).symm)) ∧
      (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
        (∀ s, P s = H (betaLoop i s)) → P.Homotopic
          (((footApproach i true).trans (footCircleRight i)).trans
            (footApproach i true).symm))) ∧
    ∀ Dt Db : C(standardSurface g, (claspBottomTop g).exterior),
      (∀ x ∈ flatPart g, (Dt x : (claspBottomTop g).carrier) =
        (claspBottomTop g).param (faceUnder true x)) →
      (∀ k t ζ, (Dt (handleTube g (k, t, ζ)) : (claspBottomTop g).carrier) =
        (claspBottomTop g).tube (.inl k) (BottomTopTangle.sideParam (σ t) ζ)) →
      (∀ x ∈ flatPart g, (Db x : (claspBottomTop g).carrier) =
        (claspBottomTop g).param (faceUnder false x)) →
      (∀ k t ζ, (Db (handleTube g (k, t, ζ)) : (claspBottomTop g).carrier) =
        (claspBottomTop g).tube (.inr k) (BottomTopTangle.sideParam t ζ)) →
      ∃ Ψ : C((Cobordism.identity g).carrier, (claspBottomTop g).carrier),
        IsEmbedding Ψ ∧ range Ψ = (claspBottomTop g).exterior ∧
        (∀ x, Ψ ((Cobordism.identity g).top x) = Dt x) ∧
        (∀ x, Ψ ((Cobordism.identity g).bottom x) = Db (H x)) ∧
        ∀ p, Ψ ((Cobordism.identity g).side p) = (claspBottomTop g).side p

/-- **The evident dig of a row of clasps**: if the exterior is a product with the bottom read after
an exchange of the based loops, the dug cobordism is the product with the bottom read after that
exchange, and evident digs with their tops so changed are presented. -/
theorem exists_claspInputs {g : ℕ}
    (hΨ : HasClaspProduct g) :
    ∃ (H : standardSurface g ≃ₜ standardSurface g)
      (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x),
      (∀ (f : ℕ) (T : BottomTopTangle g f) (M : Cobordism g f) (j : C(M.carrier, T.carrier)),
        T.IsEvidentDig M j → T.Presents (M.reparametrise H hH)) ∧
      ∀ (C : Cobordism g g) (j : C(C.carrier, (claspBottomTop g).carrier)),
        (claspBottomTop g).IsEvidentDig C j →
          ∃ Φ : (Cobordism.identity g).carrier ≃ₜ C.carrier,
            (∀ x, Φ ((Cobordism.identity g).top x) = C.top x) ∧
            (∀ x, Φ ((Cobordism.identity g).bottom x) = C.bottom (H x)) ∧
            ∀ p, Φ ((Cobordism.identity g).side p) = C.side p := by
  obtain ⟨H, hH, hbase, hloops, hΨ⟩ := hΨ
  have hH' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x :=
    fun x hx => hH x (apply_two_eq_zero_of_rim x.2 hx) hx
  refine ⟨H, hH', fun f T M j hj => hj.presents_reparametrise hH' hbase hloops, fun C j hj => ?_⟩
  obtain ⟨Dt, -, hDtf, hDtt, -⟩ := (claspBottomTop g).isFaceArcs_top.exists_map (claspBottomTop g)
  obtain ⟨Db, -, hDbf, hDbt, -⟩ :=
    (claspBottomTop g).isFaceArcs_bottom.exists_map (claspBottomTop g)
  obtain ⟨Ψ, hΨi, hΨr, hΨt, hΨb, hΨs⟩ := hΨ Dt Db hDtf hDtt hDbf hDbt
  let eC := hj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hj.range_eq)
  let eI := hΨi.toHomeomorph.trans (Homeomorph.setCongr hΨr)
  have key : ∀ a b, Ψ a = j b → (eI.trans eC.symm) a = b := fun a b e =>
    eC.symm_apply_eq.2 (Subtype.ext e)
  exact ⟨eI.trans eC.symm, fun x => key _ _ ((hΨt x).trans (hj.top_eq hDtf hDtt x).symm),
    fun x => key _ _ ((hΨb x).trans (hj.bottom_eq hDbf hDbt (H x)).symm),
    fun p => key _ _ ((hΨs p).trans (hj.side_eq p).symm)⟩

/-- **Stacks present composites**, given the product exterior of the rows of clasps. -/
theorem stackPresents_of_claspProduct (hΨ : ∀ g : ℕ, HasClaspProduct g) : StackPresents :=
  stackPresents_of_inputs fun g => exists_claspInputs (hΨ g)

end FiniteTypeFoundations
