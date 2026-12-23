/-
Connected loops of loops.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.FibreArrows
import Canon.FusionFieldTheory.Proofs.Core.PathArrow
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Spaces with connected loops

For a Kan complex `K` and a vertex `e` we say that the loops at `e` are connected when the space of
paths from `e` to `e` has at most one path component. This is invariant under weak equivalences,
depends only on the component of `e` and passes to products; it passes to a union of path
components. Applied to spaces of loops it computes connectedness of loops of loops.

* `FusionFieldTheory.Converse.loopsConnected_iff_of_isWeakEquivalence`,
  `FusionFieldTheory.Converse.LoopsConnected.congr`, `FusionFieldTheory.Converse.LoopsConnected.prod`:
  the properties.
* `FusionFieldTheory.Converse.loopsConnected_idPoint_const`: the loops of loops read off from the
  identity of the constant simplicial space.
* `FusionFieldTheory.Converse.loopsConnected_constLoop`: in a complete Segal space the loops of
  loops of the objects are connected when those of the arrows at the identity are.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace FusionFieldTheory.Converse

variable {K K' : SSet.{u}}

/-- The loops of `K` at `e` are connected. -/
def LoopsConnected (K : SSet.{u}) (e : K _⦋0⦌) : Prop :=
  Subsingleton (SSet.π₀ (hoPullback (SSet.const e : Δ[0] ⟶ K) (SSet.const e : Δ[0] ⟶ K)))

/-- The constant loop. -/
noncomputable def constLoop (K : SSet.{u}) (e : K _⦋0⦌) :
    (hoPullback (SSet.const e : Δ[0] ⟶ K) (SSet.const e : Δ[0] ⟶ K)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := 𝟙 Δ[0]) (b := 𝟙 Δ[0]) rfl)

/-- The map of spaces of loops induced by a map. -/
noncomputable def loopsMap (φ : K ⟶ K') {e : K _⦋0⦌} {e' : K' _⦋0⦌}
    (he : φ.app (op ⦋0⦌) e = e') :
    hoPullback (SSet.const e : Δ[0] ⟶ K) (SSet.const e : Δ[0] ⟶ K) ⟶
      hoPullback (SSet.const e' : Δ[0] ⟶ K') (SSet.const e' : Δ[0] ⟶ K') :=
  hoPullback.map (𝟙 _) (𝟙 _) φ (by rw [SSet.const_comp, he, Category.id_comp])
    (by rw [SSet.const_comp, he, Category.id_comp])

/-- The constant loop is sent to the constant loop. -/
theorem loopsMap_constLoop (φ : K ⟶ K') {e : K _⦋0⦌} {e' : K' _⦋0⦌}
    (he : φ.app (op ⦋0⦌) e = e') :
    (loopsMap φ he).app (op ⦋0⦌) (constLoop K e) = constLoop K' e' := by
  rw [constLoop, ← SSet.yonedaEquiv_comp, loopsMap, hoPullback.lift_map]
  exact congrArg SSet.yonedaEquiv
    (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _))

/-- A weak equivalence gives a weak equivalence of the spaces of loops. -/
theorem isWeakEquivalence_loopsMap [SSet.KanComplex K] [SSet.KanComplex K'] (φ : K ⟶ K')
    (hφ : IsWeakEquivalence φ) {e : K _⦋0⦌} {e' : K' _⦋0⦌} (he : φ.app (op ⦋0⦌) e = e') :
    IsWeakEquivalence (loopsMap φ he) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) hφ _ _

/-- Connectedness of the loops is invariant under weak equivalences. -/
theorem loopsConnected_iff_of_isWeakEquivalence [SSet.KanComplex K] [SSet.KanComplex K']
    (φ : K ⟶ K') (hφ : IsWeakEquivalence φ) {e : K _⦋0⦌} {e' : K' _⦋0⦌}
    (he : φ.app (op ⦋0⦌) e = e') : LoopsConnected K e ↔ LoopsConnected K' e' :=
  (Equiv.ofBijective _ (isWeakEquivalence_loopsMap φ hφ he).bijective_mapπ₀).subsingleton_congr

/-- Connectedness of the loops depends only on the component of the base point. -/
theorem LoopsConnected.congr [SSet.KanComplex K] {e e' : K _⦋0⦌}
    (h : SSet.π₀.mk e = SSet.π₀.mk e') (hL : LoopsConnected K e) : LoopsConnected K e' := by
  obtain ⟨c, h₀, h₁⟩ :=
    (pathSpace.exists_hom_iff_nonempty_edge e e').2 (nonempty_edge_of_π₀_mk_eq _ h)
  have := kanComplex_pathSpace K
  have ev : ∀ (i : Fin 2) (v : K _⦋0⦌), c ≫ pathSpace.ev K i = SSet.const v →
      (pathSpace.ev K i).app (op ⦋0⦌) (SSet.yonedaEquiv c) = v := fun i v hv => by
    rw [← SSet.yonedaEquiv_comp, hv, SSet.yonedaEquiv_const]
  exact (loopsConnected_iff_of_isWeakEquivalence _ (isWeakEquivalence_pathSpace_ev K 1)
    (ev 1 e' h₁)).1 ((loopsConnected_iff_of_isWeakEquivalence _
      (isWeakEquivalence_pathSpace_ev K 0) (ev 0 e h₀)).2 hL)

section Prod

variable (a : K _⦋0⦌) (b : K' _⦋0⦌)

/-- A pair of loops is a loop in the product. -/
noncomputable def loopsPair :
    hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const a : Δ[0] ⟶ K) ⊗
        hoPullback (SSet.const b : Δ[0] ⟶ K') (SSet.const b : Δ[0] ⟶ K') ⟶
      hoPullback (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K')
        (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K') :=
  hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (pathSpace.pair (fst _ _ ≫ hoPullback.path _ _) (snd _ _ ≫ hoPullback.path _ _))
    (by
      rw [pathSpace.pair_ev, Category.assoc, Category.assoc, ← hoPullback.condition₀,
        ← hoPullback.condition₀]
      ext : 1 <;> simp [SSet.comp_const])
    (by
      rw [pathSpace.pair_ev, Category.assoc, Category.assoc, ← hoPullback.condition₁,
        ← hoPullback.condition₁]
      ext : 1 <;> simp [SSet.comp_const])

/-- The constant map to a pair is the pair of the constant maps. -/
theorem const_pair : (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K') =
    lift (SSet.const a) (SSet.const b) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((SSet.const_comp _ _).trans (lift_fst _ _).symm)
    ((SSet.const_comp _ _).trans (lift_snd _ _).symm)

/-- Every loop in the product is a pair of loops. -/
theorem isIso_loopsPair : IsIso (loopsPair a b) := by
  let p := hoPullback.map (f := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (g := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (f' := (SSet.const a : Δ[0] ⟶ K)) (g' := (SSet.const a : Δ[0] ⟶ K))
    (𝟙 Δ[0]) (𝟙 Δ[0]) (fst K K') (by simp) (by simp)
  let q := hoPullback.map (f := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (g := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (f' := (SSet.const b : Δ[0] ⟶ K')) (g' := (SSet.const b : Δ[0] ⟶ K'))
    (𝟙 Δ[0]) (𝟙 Δ[0]) (snd K K') (by simp) (by simp)
  have hp : p ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫ (ihom Δ[1]).map (fst K K') :=
    hoPullback.map_path _ _ _ _ _
  have hq : q ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫ (ihom Δ[1]).map (snd K K') :=
    hoPullback.map_path _ _ _ _ _
  refine ⟨lift p q, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, ?_⟩
  · rw [Category.id_comp, Category.assoc, lift_fst]
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)
    rw [Category.assoc, hp, ← Category.assoc, loopsPair, hoPullback.mk_path,
      uncurry_natural_right, pathSpace.pair, uncurry_curry, lift_fst]
  · rw [Category.id_comp, Category.assoc, lift_snd]
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)
    rw [Category.assoc, hq, ← Category.assoc, loopsPair, hoPullback.mk_path,
      uncurry_natural_right, pathSpace.pair, uncurry_curry, lift_snd]
  · refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)
    rw [Category.assoc, loopsPair, hoPullback.mk_path, pathSpace.comp_pair, lift_fst_assoc,
      lift_snd_assoc, hp, hq, pathSpace.pair, uncurry_curry, Category.id_comp,
      uncurry_natural_right, uncurry_natural_right]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)

variable {a b}

/-- Connectedness of loops passes to products. -/
theorem LoopsConnected.prod [SSet.KanComplex K] [SSet.KanComplex K'] (ha : LoopsConnected K a)
    (hb : LoopsConnected K' b) : LoopsConnected (K ⊗ K') ((a, b) : (K ⊗ K') _⦋0⦌) := by
  unfold LoopsConnected
  rw [const_pair a b]
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const a : Δ[0] ⟶ K)
  have := kanComplex_hoPullback (SSet.const b : Δ[0] ⟶ K') (SSet.const b : Δ[0] ⟶ K')
  have := isIso_loopsPair a b
  have hs := (isWeakEquivalence_of_isIso (loopsPair a b)).bijective_mapπ₀.2
  refine ⟨fun c d => ?_⟩
  obtain ⟨p, rfl⟩ := hs c
  obtain ⟨q, rfl⟩ := hs d
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective p
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨γ₁⟩ := nonempty_edge_of_π₀_mk_eq _ (ha.elim (SSet.π₀.mk p.1) (SSet.π₀.mk q.1))
  obtain ⟨γ₂⟩ := nonempty_edge_of_π₀_mk_eq _ (hb.elim (SSet.π₀.mk p.2) (SSet.π₀.mk q.2))
  exact congrArg _ (SSet.π₀.sound (SSet.Edge.mk (γ₁.edge, γ₂.edge)
    (Prod.ext γ₁.src_eq γ₂.src_eq) (Prod.ext γ₁.tgt_eq γ₂.tgt_eq)))

end Prod

/-- The image of the constant loop among the points over the diagonal. -/
theorem lift_comp_pathToDiagonalFibre (e : K _⦋0⦌) :
    hoPullback.lift (f := (SSet.const e : Δ[0] ⟶ K)) (g := (SSet.const e : Δ[0] ⟶ K))
        (a := 𝟙 Δ[0]) (b := 𝟙 Δ[0]) rfl ≫
        pathToDiagonalFibre (SSet.const e : Δ[0] ⟶ K) (SSet.const e) =
      hoPullback.lift (f := lift (𝟙 K) (𝟙 K)) (a := SSet.const e) (b := 𝟙 Δ[0])
        (g := (lift (SSet.const e) (SSet.const e) : Δ[0] ⟶ K ⊗ K))
        (by ext : 1 <;> simp) := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, pathToDiagonalFibre_fst, hoPullback.lift_fst_assoc]
    exact (Category.id_comp _).trans (hoPullback.lift_fst _).symm
  · rw [Category.assoc, pathToDiagonalFibre_path, pathSpace.comp_pair, hoPullback.lift_path,
      hoPullback.lift_fst_assoc, hoPullback.lift_path, Category.id_comp]
    apply uncurry_injective
    rw [pathSpace.pair, uncurry_curry]
    simp only [pathSpace.const, uncurry_natural_left, uncurry_curry]
    ext : 1 <;> simp

/-- Connected loops of loops give connected loops at the identity arrow of the constant
simplicial space. -/
theorem loopsConnected_idPoint_const [SSet.KanComplex K] {e : K _⦋0⦌}
    (h : LoopsConnected _ (constLoop K e)) :
    LoopsConnected _ (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor K K
  have := kanComplex_hoPullback (SSet.const e : Δ[0] ⟶ K) (SSet.const e : Δ[0] ⟶ K)
  have := kanComplex_hoPullback (lift (𝟙 K) (𝟙 K))
    (lift (SSet.const e) (SSet.const e) : Δ[0] ⟶ K ⊗ K)
  refine (loopsConnected_iff_of_isWeakEquivalence _
    (isWeakEquivalence_pathToDiagonalFibre (SSet.const e : Δ[0] ⟶ K) (SSet.const e)) ?_).1 h
  rw [constLoop, ← SSet.yonedaEquiv_comp, lift_comp_pathToDiagonalFibre]
  exact congrArg SSet.yonedaEquiv
    (hoPullback.lift_congr _ (congrArg SSet.const (by simp [SimplicialObject.σ])) rfl)

/-- Connectedness of the loops of loops passes to products. -/
theorem loopsConnected_constLoop_prod [SSet.KanComplex K] [SSet.KanComplex K'] {a : K _⦋0⦌}
    {b : K' _⦋0⦌} (ha : LoopsConnected _ (constLoop K a))
    (hb : LoopsConnected _ (constLoop K' b)) :
    LoopsConnected _ (constLoop (K ⊗ K') ((a, b) : (K ⊗ K') _⦋0⦌)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor K K'
  have := kanComplex_hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const a : Δ[0] ⟶ K)
  have := kanComplex_hoPullback (SSet.const b : Δ[0] ⟶ K') (SSet.const b : Δ[0] ⟶ K')
  have := kanComplex_tensor (hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const a : Δ[0] ⟶ K))
    (hoPullback (SSet.const b : Δ[0] ⟶ K') (SSet.const b : Δ[0] ⟶ K'))
  have := kanComplex_hoPullback (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K')
    (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K')
  have he := (const_pair a b).symm
  have := isIso_loopsPair a b
  have := hoPullback.isIso_map (f := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (g := (lift (SSet.const a) (SSet.const b) : Δ[0] ⟶ K ⊗ K'))
    (f' := (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K'))
    (g' := (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K'))
    (𝟙 Δ[0]) (𝟙 Δ[0]) (𝟙 (K ⊗ K')) (by simpa using he) (by simpa using he)
  let ψ := loopsPair a b ≫ hoPullback.map
    (f' := (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K'))
    (g' := (SSet.const ((a, b) : (K ⊗ K') _⦋0⦌) : Δ[0] ⟶ K ⊗ K'))
    (𝟙 Δ[0]) (𝟙 Δ[0]) (𝟙 (K ⊗ K')) (by simpa using he) (by simpa using he)
  refine (loopsConnected_iff_of_isWeakEquivalence ψ (isWeakEquivalence_of_isIso ψ) ?_).1
    (ha.prod hb)
  have hpair : ((constLoop K a, constLoop K' b) :
      (hoPullback (SSet.const a : Δ[0] ⟶ K) (SSet.const a : Δ[0] ⟶ K) ⊗
        hoPullback (SSet.const b : Δ[0] ⟶ K') (SSet.const b : Δ[0] ⟶ K')) _⦋0⦌) =
      SSet.yonedaEquiv (lift (hoPullback.lift (a := 𝟙 Δ[0]) (b := 𝟙 Δ[0]) rfl)
        (hoPullback.lift (a := 𝟙 Δ[0]) (b := 𝟙 Δ[0]) rfl)) := rfl
  refine (congrArg _ hpair).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)
  have hψ : ψ ≫ hoPullback.path _ _ = loopsPair a b ≫ hoPullback.path _ _ :=
    (Category.assoc _ _ _).trans (congrArg (loopsPair a b ≫ ·) ((hoPullback.map_path _ _ _ _ _).trans
      ((congrArg (_ ≫ ·) ((ihom Δ[1]).map_id _)).trans (Category.comp_id _))))
  rw [Category.assoc, hψ, loopsPair, hoPullback.mk_path, pathSpace.comp_pair, lift_fst_assoc,
    lift_snd_assoc, hoPullback.lift_path, hoPullback.lift_path, hoPullback.lift_path,
    pathSpace.pair, uncurry_curry, ← he]
  simp only [pathSpace.const, uncurry_natural_left, uncurry_curry]
  ext : 1 <;> simp

variable (Z : SimplicialObject SSet.{u}) (x : (Z _⦋0⦌) _⦋0⦌)

/-- The constant loop goes to the identity among the invertible arrows. -/
theorem pathToInvArrow_constLoop :
    (Core.invMapInclusion Z x x).app (op ⦋0⦌)
        ((Core.pathToInvArrow Z x x).app (op ⦋0⦌) (constLoop (Z _⦋0⦌) x)) =
      mapSpace.idPoint Z x := by
  rw [constLoop, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  refine ((congrArg (· ≫ Core.invMapInclusion Z x x) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ hoPullback.map _ _ _ _ _) (lift_comp_pathToDiagonalFibre x)).trans
      (hoPullback.lift_map _ _ _ _ _ _)))).trans (hoPullback.lift_map _ _ _ _ _ _)).trans ?_
  refine hoPullback.lift_congr _ ?_ ?_
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toInvSpace_ι Z)).trans
      (SSet.const_comp _ _))
  · exact (Category.comp_id _).trans (Category.comp_id _)

/-- In a complete Segal space the loops of loops of objects at `x` are connected when the loops of
arrows at the identity of `x` are. -/
theorem loopsConnected_constLoop (h : IsCompleteSegalSpace Z)
    (hL : LoopsConnected _ (mapSpace.idPoint Z x)) :
    LoopsConnected _ (constLoop (Z _⦋0⦌) x) := by
  have := h.1.1 0
  have := h.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_invSpace h.1.1
  have := kanComplex_hoPullback (SSet.const x : Δ[0] ⟶ Z _⦋0⦌) (SSet.const x : Δ[0] ⟶ Z _⦋0⦌)
  have : SSet.KanComplex (Core.invMapSpace Z x x) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (mapSpace Z x x) := kanComplex_hoPullback _ _
  refine (loopsConnected_iff_of_isWeakEquivalence _
    (Core.isWeakEquivalence_pathToInvArrow Z x x h) rfl).2 ?_
  let p := (Core.pathToInvArrow Z x x).app (op ⦋0⦌) (constLoop (Z _⦋0⦌) x)
  rw [← pathToInvArrow_constLoop Z x] at hL
  change Subsingleton _ at hL
  let i := Core.invMapInclusion Z x x
  have hi : Mono i := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
    (Core.isPullback_invMapInclusion Z x x).flip
    (MorphismProperty.monomorphisms.infer_property (invSpace Z).ι)
  have := fibration_invSpace_ι h.1.1
  have : Fibration i := Core.fibration_invMapInclusion Z x x h.1.1
  have := kanComplex_hoPullback (SSet.const (i.app (op ⦋0⦌) p) : Δ[0] ⟶ mapSpace Z x x)
    (SSet.const (i.app (op ⦋0⦌) p) : Δ[0] ⟶ mapSpace Z x x)
  refine ⟨fun c d => ?_⟩
  obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ (hL.elim
    (SSet.π₀.mk ((loopsMap i rfl).app (op ⦋0⦌) u)) (SSet.π₀.mk ((loopsMap i rfl).app (op ⦋0⦌) v)))
  let ρ := SSet.yonedaEquiv.symm γ.edge
  let L : Δ[1] ⊗ Δ[1] ⟶ mapSpace Z x x := uncurry (ρ ≫ hoPullback.path _ _)
  have hr : SSet.Subcomplex.range (L ≫ (hoPullback.fst _ _ : mapSpace Z x x ⟶ Z _⦋1⦌)) ≤
      invSpace Z := range_le_invSpace _ fun t => by
    refine (Core.exists_invMapInclusion_eq_iff Z x x _).1 ⟨p, ?_⟩
    obtain ⟨j, hj⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t.1
    have he : L.app (op ⦋0⦌) t = ((pathSpace.incl Δ[1] j) ≫ L).app (op ⦋0⦌) t.2 :=
      congrArg (fun t => L.app (op ⦋0⦌) t) (Prod.ext (hj.symm.trans (const_app_vertex (K := Δ[1]) (SSet.stdSimplex.obj₀Equiv.symm j) t.2).symm) rfl)
    have hev : (ρ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ j = SSet.const (i.app (op ⦋0⦌) p) := by
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, (rfl : j = j)⟩
      · rw [Category.assoc, ← hoPullback.condition₀, SSet.comp_const, SSet.comp_const]
      · rw [Category.assoc, ← hoPullback.condition₁, SSet.comp_const, SSet.comp_const]
    rw [← pathSpace.comp_ev, hev] at he
    exact (he.trans (const_app_vertex _ _)).symm
  let L' := (Core.isPullback_invMapInclusion Z x x).lift L (SSet.Subcomplex.lift _ hr)
    (SSet.Subcomplex.lift_ι _ _).symm
  have hL' : L' ≫ i = L := (Core.isPullback_invMapInclusion Z x x).lift_fst _ _ _
  have hev : ∀ j, curry L' ≫ pathSpace.ev _ j =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const p := fun j => by
    have e : (curry L' ≫ pathSpace.ev _ j) ≫ i = (ρ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ j := by
      rw [Category.assoc, ← pathSpace.map_ev, ← Category.assoc, ← curry_natural_right, hL',
        curry_uncurry]
    rw [← cancel_mono i, e]
    obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, (rfl : j = j)⟩
    · rw [Category.assoc, ← hoPullback.condition₀, SSet.comp_const, SSet.comp_const,
        SSet.comp_const, SSet.const_comp]
    · rw [Category.assoc, ← hoPullback.condition₁, SSet.comp_const, SSet.comp_const,
        SSet.comp_const, SSet.const_comp]
  let E : Δ[1] ⟶ hoPullback (SSet.const p : Δ[0] ⟶ Core.invMapSpace Z x x) (SSet.const p) :=
    hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) (SSet.stdSimplex.isTerminalObj₀.from _)
      (curry L') (hev 0).symm (hev 1).symm
  have hE : E ≫ loopsMap i rfl = ρ := by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, loopsMap, hoPullback.map_path, hoPullback.mk_path_assoc,
      ← curry_natural_right, hL', curry_uncurry]
  have : Mono (loopsMap i (rfl : i.app (op ⦋0⦌) p = _)) := ⟨fun φ ψ e => by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (uncurry_injective ?_)
    have e' := congrArg (fun f => uncurry (f ≫ hoPullback.path _ _)) e
    simp only [loopsMap, Category.assoc, hoPullback.map_path] at e'
    rwa [← Category.assoc, ← Category.assoc, uncurry_natural_right, uncurry_natural_right,
      cancel_mono] at e'⟩
  have hend : ∀ (j : Fin 2) (w : _), intervalVertex j ≫ ρ =
      SSet.const ((loopsMap i (rfl : i.app (op ⦋0⦌) p = _)).app (op ⦋0⦌) w) →
      SSet.yonedaEquiv (intervalVertex j ≫ E) = w := fun j w hw => by
    rw [← Equiv.eq_symm_apply, ← cancel_mono (loopsMap i rfl), Category.assoc, hE, hw,
      SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  have := π₀_mk_interval E
  rwa [hend 0 u (intervalVertex_zero_comp_edge γ), hend 1 v (intervalVertex_one_comp_edge γ)]
    at this

end FusionFieldTheory.Converse
