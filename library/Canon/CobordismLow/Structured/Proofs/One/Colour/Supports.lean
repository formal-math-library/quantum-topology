import Canon.CobordismLow.Structured.Proofs.Local.FiniteSupport
import Canon.CobordismLow.Structured.Proofs.One.Colour.Finite
import Canon.CobordismLow.Structured.Proofs.One.Open.Special
import Canon.CobordismLow.Structured.Proofs.One.Open.Track
import Canon.CobordismLow.Structured.Proofs.Semiadditive.Power

/-!
# The copies of the framed bordisms are jointly local

For discrete colours with a section of the orbits, the copies of the framed bordisms without
compact pieces at the points of the section map jointly to all the bordisms of these colours by a
local map: each family has finitely many indices, and for finitely many indices the bordisms are
levelwise equivalent to a power of the framed bordisms.

## Main results

* `CobordismLow.DimensionOne.isLocal_sigmaDesc_colourι`: the copies are jointly local.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon.Bordism HigherCat
open CartesianMonoidalCategory (toUnit)
open CobordismLow.Coproduct.Colouring (pickLabel pickLabel_segalMorphism)

namespace CobordismLow.DimensionOne

open Local

variable {S : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) S] [TopologicalSpace S]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) S]

variable [DiscreteTopology S] {J : Type} {u : J → S}
  (hu : Function.Bijective fun x : (Matrix.orthogonalGroup (Fin 1) ℝ) × J ↦ x.1 • u x.2)

/-- A family without compact pieces has finitely many indices: those of the crossings at one
parameter. -/
theorem exists_hasIndices {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (structureClassType 1 S)) m k a)
    (h : HasNoCompactPiece σ.family) : ∃ T : Finset J, HasIndices hu T σ := by
  classical
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  let ψ : TangentField (structureClassType 1 S) σ.family.total := σ.str
  let φ := normalFraming hu ψ
  let f : σ.family.total → J := fun p ↦ colourIndex hu (ψ.value p)
  have hf : IsLocallyConstant f :=
    (isLocallyConstant_colourIndex hu).comp_continuous ψ.continuous_value
  let s₀ : Canon.TopologicalSimplex a.len := stdSimplex.vertex 0
  let g : {q // q ∈ crossingPts σ.family φ s₀} → J := fun q ↦
    f ⟨_, ((mem_crossingPts σ.family φ s₀).1 q.2).1⟩
  refine ⟨Finset.univ.image g, fun p ↦ ?_⟩
  obtain ⟨q, hq, hqc⟩ := exists_isCrossing_mem_component h φ p.2
  let C := connectedComponentIn (memberAt σ.family p.1.2) p.1.1
  have : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hcomp : Continuous fun e : C ↦
      (⟨(e.1, p.1.2), connectedComponentIn_subset (memberAt σ.family p.1.2) p.1.1 e.2⟩ :
        σ.family.total) :=
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have h₁ : f p = f ⟨_, hq.1⟩ :=
    (hf.comp_continuous hcomp).apply_eq_of_preconnectedSpace ⟨_, mem_connectedComponentIn p.2⟩
      ⟨_, hqc⟩
  let r := transportPt σ.family φ p.1.2 s₀ q
  have hsec : Continuous fun t ↦ (⟨_, (hq.transportPt (t := t)).1⟩ : σ.family.total) :=
    (continuous_crossingPos_transportPt hq).subtype_mk _
  have h₂ : f ⟨_, (hq.transportPt (t := p.1.2)).1⟩ = f ⟨_, (hq.transportPt (t := s₀)).1⟩ :=
    (hf.comp_continuous hsec).apply_eq_of_preconnectedSpace p.1.2 s₀
  simp only [transportPt_self] at h₂
  exact Finset.mem_image.2 ⟨⟨r, (mem_crossingPts σ.family φ s₀).2 hq.transportPt⟩,
    Finset.mem_univ _, (h₁.trans h₂).symm⟩

variable [DecidableEq J]

omit [DecidableEq J] in
/-- With indices in a finite set, splitting by index is a weak equivalence at every index. -/
theorem isWeakEquivalence_colourSplit_app (T : Finset J) (d : Index) :
    IsWeakEquivalence ((colourSplit hu T).app d) := by
  obtain ⟨m, K⟩ := d
  let M : ℕ := m
  have := isIso_sortColours hu (T := T) (M := M) K
  let φ : ∀ _ : {j // j ∈ T}, @Quiver.Hom SegalGamma _ (M * T.card : ℕ) (show SegalGamma from M) :=
    fun j ↦ Bridge.fromCanonGamma.map (pickLabel M (T.equivFin j))
  let e : (Σ _ : {j // j ∈ T}, Fin M) ≃ Fin (M * T.card) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans
      (((Equiv.refl _).prodCongr T.equivFin).trans finProdFinEquiv))
  have h := isWeakEquivalence_pi_lift_openBord_map (fun _ : {j // j ∈ T} ↦ M) φ e
    (fun j γ ↦ pickLabel_segalMorphism (T.equivFin j) γ) K
  refine (congrArg IsWeakEquivalence (?_ : sortColours hu T K M ≫
    (Limits.Pi.lift fun j : {j // j ∈ T} ↦ openBord.map (pickMap K M (T.equivFin j))) = _)).mp
      ((isWeakEquivalence_of_isIso _).comp h)
  refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.lift_π _ j)).trans
    ((sortColours_pickLabel hu K (T.equivFin j)).trans
      (NatTrans.congr_app (colourSplit_prodProj hu T j) (labelIndex K M)).symm))

/-- The copies at the indices of a finite set are jointly local in the bordisms of these
indices. -/
theorem isLocal_sigmaDesc_colourLift (T : Finset J) :
    Local.IsLocal (Local.sigmaDesc fun j : {j // j ∈ T} ↦ colourLift hu T j) := by
  refine Semiadditive.isLocal_sigmaDesc_of_levelwise_power openBord
    isWeakEquivalence_toUnit_openBord_zero
    (colourSplit hu T) (isWeakEquivalence_colourSplit_app hu T) _ fun i j U ↦ ?_
  rw [colourSplit_prodProj, ← NatTrans.comp_app, colourLift_colourComp]
  exact if_congr (T.equivFin.injective.eq_iff.trans eq_comm) rfl rfl

/-- The copy at an index, onto the bordisms of that index. -/
noncomputable def colourOnly (j : J) : openBord ⟶ (colourSub hu {j}).toDiagram :=
  colourLift hu {j} ⟨j, Finset.mem_singleton_self j⟩

omit [DecidableEq J] in
/-- The copy at an index is all the bordisms of that index. -/
theorem isIso_colourOnly (j : J) : IsIso (colourOnly hu j) :=
  Local.Sub.isIso_lift (colourι (u j)) (colourSub hu {j})
    (fun _ _ ↦ Finset.mem_singleton.2 (colourIndex_mk hu _ _))
    (fun {_ _} x y e ↦ Subtype.ext ((framedField_colourField hu j x.1).symm.trans
      ((congrArg (framedField hu) (congrArg Subtype.val e)).trans
        (framedField_colourField hu j y.1))))
    fun {_ _} z hz ↦ ⟨⟨framedField hu z.1, z.2⟩, Subtype.ext
      (colourField_framedField hu z.1 j fun p ↦ Finset.mem_singleton.1 (hz p))⟩

omit [DecidableEq J] in
include hu in
/-- The copies of the framed bordisms at the points of a section are jointly local in the
bordisms without compact pieces of these colours. -/
theorem isLocal_sigmaDesc_colourι :
    Local.IsLocal (Local.sigmaDesc fun j ↦ colourι (u j)) := by
  classical
  have hmono : ∀ ⦃T T' : Finset J⦄, T ⊆ T' → colourSub hu T ≤ colourSub hu T' :=
    fun _ _ hTT _ _ _ hz p ↦ hTT (hz p)
  have := isIso_colourOnly hu
  have hfin : ∀ T : Finset J, Local.IsLocal (Local.sigmaDesc fun i : {i // i ∈ T} ↦
      Local.Sub.homOfLE (hmono (Finset.singleton_subset_iff.2 i.2))) := fun T ↦ by
    refine ((Local.isLocal_sigmaMap (fun i : {i // i ∈ T} ↦ colourOnly hu i.1)
      fun i ↦ Local.isLocal_of_isIso _).of_comp_left ?_)
    convert isLocal_sigmaDesc_colourLift hu T using 1
    exact Local.sigma_hom_ext fun _ ↦ rfl
  have h := Local.isLocal_sigmaDesc_of_finiteSupport (colourSub hu) hmono
    (fun T T' d l z hz hz' p ↦ Finset.mem_inter.2 ⟨hz p, hz' p⟩)
    (fun d l z ↦ exists_hasIndices hu z.1 z.2) hfin
  have hc := (Local.isLocal_sigmaMap (fun j ↦ colourOnly hu j)
    fun j ↦ Local.isLocal_of_isIso _).comp h
  convert hc using 1
  exact Local.sigma_hom_ext fun _ ↦ rfl

end CobordismLow.DimensionOne
