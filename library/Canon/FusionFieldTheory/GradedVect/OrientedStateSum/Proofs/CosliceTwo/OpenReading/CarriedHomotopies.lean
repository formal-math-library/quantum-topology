/-
Homotopies of maps of diagrams which carry a contractible part into a given one.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RelativeLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SquareFillers
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Homotopies which carry a part into a given one

Let a part of a diagram be contractible and let two maps into a fibrant diagram send it into a
contractible diagram over the target.  If they are homotopic at all, the homotopy moves the part
along a loop, which is that of one vertex.  So when at that vertex paths between values of the
contractible diagram are homotopic relative to their ends, there is a homotopy which carries the
part into the contractible diagram.

## Main results

* `HigherCat.exists_edge_over_square`: edges moved over squares below a trivial fibration.
* `FusionFieldTheory.exists_homotopy_carrying_part`: **the homotopy.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd toUnit)
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- The inclusion of the ends of the interval. -/
abbrev endsInclusion : (∂Δ[1] : SSet.{u}) ⟶ Δ[1] := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι

/-- Maps out of the ends of the interval agree when they do at the two vertices. -/
theorem endsInclusion_comp_ext {p q : (Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ v : Fin 2, intervalVertex v ≫ p = intervalVertex v ≫ q) :
    endsInclusion ≫ p = endsInclusion ≫ q := by
  ext n ⟨s, hs⟩
  obtain ⟨v, hv⟩ : ∃ v, v = SSet.stdSimplex.asOrderHom s 0 := ⟨_, rfl⟩
  have hs' : s = (intervalVertex v).app n
      ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app n s) := by
    induction n using Opposite.rec with | _ n => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    ext a
    exact congrArg Fin.val ((boundaryOne_asOrderHom_eq ⟨s, hs⟩ a 0).trans hv.symm)
  change p.app n s = q.app n s
  rw [hs']
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h v) n) _

/-- The vertices of the interval are among its ends. -/
theorem exists_comp_endsInclusion (v : Fin 2) :
    ∃ c : (Δ[0] : SSet.{u}) ⟶ ∂Δ[1], c ≫ endsInclusion = intervalVertex v := by
  fin_cases v
  exacts [⟨SSet.boundary.ι (1 : Fin 2),
      (SSet.boundary.ι_ι _).trans SSet.stdSimplex.δ_one_eq_const⟩,
    ⟨SSet.boundary.ι (0 : Fin 2), (SSet.boundary.ι_ι _).trans SSet.stdSimplex.δ_zero_eq_const⟩]

/-- **Edges moved over squares**: an edge lifts an edge with the same ends below a fibration when
below a trivial fibration after it the two are homotopic relative to their ends. -/
theorem exists_edge_over_square {r : X ⟶ Y} [Fibration r] {π : Y ⟶ Z}
    (hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π) (q₀ : (Δ[1] : SSet.{u}) ⟶ X)
    (e : (Δ[1] : SSet.{u}) ⟶ Y) (hb : endsInclusion ≫ q₀ ≫ r = endsInclusion ≫ e)
    (M : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Z) (h₀ : pathSpace.incl _ 0 ≫ M = q₀ ≫ r ≫ π)
    (h₁ : pathSpace.incl _ 1 ≫ M = e ≫ π)
    (hs : (Δ[1] : SSet.{u}) ◁ endsInclusion ≫ M = snd _ _ ≫ endsInclusion ≫ q₀ ≫ r ≫ π) :
    ∃ q : (Δ[1] : SSet.{u}) ⟶ X, endsInclusion ≫ q = endsInclusion ≫ q₀ ∧ q ≫ r = e := by
  let sq := SSet.Subcomplex.unionProd.pushoutObjObj
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  -- the boundary of a square upstairs
  have w : endsInclusion ▷ (∂Δ[1] : SSet.{u}) ≫ snd _ _ ≫ endsInclusion ≫ q₀ ≫ r =
      (∂Δ[1] : SSet.{u}) ◁ endsInclusion ≫ boundaryOneTensorDesc (q₀ ≫ r) e := by
    rw [whiskerLeft_boundaryOneTensorDesc, boundary_ι_whiskerRight_comp, ← hb]
    simp [pathSpace.incl]
  let d : sq.pt ⟶ Y := sq.isPushout.desc (snd _ _ ≫ endsInclusion ≫ q₀ ≫ r)
    (boundaryOneTensorDesc (q₀ ≫ r) e) w
  have hd : CommSq d sq.ι π M := by
    refine ⟨sq.isPushout.hom_ext ?_ ?_⟩
    · rw [sq.isPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      simp only [Category.assoc]
      exact hs.symm
    · rw [sq.isPushout.inr_desc_assoc, Functor.PushoutObjObj.inr_ι_assoc]
      refine (FusionFieldTheory.boundaryOneTensorDesc_comp _ _ _).trans ?_
      refine Eq.trans ?_ (boundary_ι_whiskerRight_comp M).symm
      rw [h₀, h₁, Category.assoc]
  have : Mono sq.ι := inferInstanceAs (Mono
    ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι)
  have : HasLiftingProperty sq.ι π := hπ _ this
  have hinl : (Δ[1] : SSet.{u}) ◁ endsInclusion ≫ hd.lift = snd _ _ ≫ endsInclusion ≫ q₀ ≫ r := by
    have h := congrArg (sq.inl ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq.isPushout.inl_desc _ _ _)
  have hinr : endsInclusion ▷ (Δ[1] : SSet.{u}) ≫ hd.lift = boundaryOneTensorDesc (q₀ ≫ r) e := by
    have h := congrArg (sq.inr ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
    exact h.trans (sq.isPushout.inr_desc _ _ _)
  obtain ⟨hG₀, hG₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hinr
  -- the homotopy of edges below, lifted
  let G := (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ hd.lift
  have hG : ∀ v : Fin 2, lift (𝟙 (Δ[1] : SSet.{u}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ G = pathSpace.incl _ v ≫ hd.lift :=
    fun v ↦ by
      simp only [G, ← Category.assoc]
      refine congrArg (· ≫ hd.lift) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]
  have htop : (fst (∂Δ[1] : SSet.{u}) Δ[1] ≫ endsInclusion ≫ q₀) ≫ r = endsInclusion ▷ Δ[1] ≫ G := by
    simp only [G, BraidedCategory.braiding_naturality_left_assoc, hinl]
    simp
  obtain ⟨Q, hQ, hj, -⟩ := exists_lift_cylinder_of_mono endsInclusion (p := r) G
    (fst (∂Δ[1] : SSet.{u}) Δ[1] ≫ endsInclusion ≫ q₀) 0 q₀ htop ((hG 0).trans hG₀).symm
    (by simp)
  refine ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ Q, ?_, ?_⟩
  · rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hj]
    simp
  · rw [Category.assoc, hQ]
    exact (hG 1).trans hG₁

end HigherCat

namespace FusionFieldTheory

open HigherCat

variable {J : Type} [SmallCategory J] {U B V R : J ⥤ SSet.{0}}

/-- Maps in one class are joined by an edge of the mapping space. -/
theorem exists_edge_between (hR : Canon.IsInjectivelyFibrant R) {f f' : B ⟶ R}
    (h : SameClass f f') : ∃ γ : Δ[1] ⟶ Canon.mapSpace B R, ∀ v : Fin 2,
      intervalVertex v ≫ γ = SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom (![f, f'] v)) := by
  have := Canon.mapSpace.kanComplex (X := B) hR
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  refine ⟨SSet.yonedaEquiv.symm E.edge, fun v ↦ ?_⟩
  fin_cases v
  · change SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ _ = _
    rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.src_eq]
    rfl
  · change SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ _ = _
    rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, E.tgt_eq]
    rfl

/-- **A homotopy which carries a contractible part into a given one.** -/
theorem exists_homotopy_carrying_part (hR : Canon.IsInjectivelyFibrant R)
    (hV : Canon.IsInjectivelyFibrant V) (cV : Canon.IsLevelwiseWeakEquivalence (toUnit V))
    (i : U ⟶ B) [Mono i] {j : J} (u₀ : Canon.mapSpace.corep j ⟶ U) [Mono u₀]
    (hu₀ : Canon.IsLevelwiseWeakEquivalence u₀) (e : V ⟶ R) {f f' : B ⟶ R} {a a' : U ⟶ V}
    (hf : i ≫ f = a ≫ e) (hf' : i ≫ f' = a' ≫ e) (h : SameClass f f')
    (hloops : ∀ p q : Δ[1] ⟶ R.obj j,
      (∀ v : Fin 2, ∃ z : (V.obj j) _⦋0⦌,
        intervalVertex v ≫ p = SSet.const ((e.app j).app (op ⦋0⦌) z)) →
      endsInclusion ≫ p = endsInclusion ≫ q →
      ∃ M : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ R.obj j, pathSpace.incl _ 0 ≫ M = p ∧
        pathSpace.incl _ 1 ≫ M = q ∧
          (Δ[1] : SSet.{0}) ◁ endsInclusion ≫ M = snd _ _ ≫ endsInclusion ≫ p) :
    ∃ (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
      (K : U ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V),
      Functor.whiskerRight i _ ≫ H = K ≫ e ∧
        (∀ d, SSet.ι₀ ≫ H.app d = f.app d) ∧ (∀ d, SSet.ι₁ ≫ H.app d = f'.app d) ∧
        (∀ d, SSet.ι₀ ≫ K.app d = a.app d) ∧ ∀ d, SSet.ι₁ ≫ K.app d = a'.app d := by
  have hU : Canon.IsInjectivelyFibrant (𝟙_ (J ⥤ SSet.{0})) := fun _ A _ _ _ _ ↦
    ⟨toUnit A, CartesianMonoidalCategory.toUnit_unique _ _⟩
  obtain ⟨κ, hκ⟩ := exists_edge_between hV (show SameClass a a' from
    sameClass_of_postcomp hV hU cV (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (CartesianMonoidalCategory.toUnit_unique _ _)))
  obtain ⟨γ, hγ⟩ := exists_edge_between hR h
  have := Canon.mapSpace.fibration_precomp i hR
  let π := Canon.mapSpace.precomp u₀ R ≫ (Canon.mapSpace.evalCorep j R).hom
  let π' := Canon.mapSpace.precomp u₀ V ≫ (Canon.mapSpace.evalCorep j V).hom
  have hπ : (MorphismProperty.monomorphisms SSet.{0}).rlp π :=
    (MorphismProperty.monomorphisms SSet.{0}).rlp.comp_mem _ _
      (Canon.mapSpace.rlp_precomp_of_isLevelwiseWeakEquivalence u₀ hu₀ hR)
      fun _ _ _ _ ↦ inferInstance
  let ek := κ ≫ Canon.mapSpace.postcomp U e
  have hek : ek ≫ π = (κ ≫ π') ≫ e.app j := by
    simp only [ek, π, π', Category.assoc, ← Canon.mapSpace.postcomp_evalCorep]
    rfl
  have hpt : ∀ {W W' R' : J ⥤ SSet.{0}} (φ : W ⟶ W') (t : W' ⟶ R'),
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom t) ≫ Canon.mapSpace.precomp φ R' =
        SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom (φ ≫ t)) := fun φ t ↦ by
    rw [SSet.yonedaEquiv_symm_comp, Canon.mapSpace.precomp_ofHom]
  have hb : endsInclusion ≫ γ ≫ Canon.mapSpace.precomp i R = endsInclusion ≫ ek := by
    refine endsInclusion_comp_ext fun v ↦ ?_
    simp only [ek, ← Category.assoc, hγ, hκ, hpt, SSet.yonedaEquiv_symm_comp,
      Canon.mapSpace.postcomp_ofHom]
    fin_cases v
    exacts [congrArg (fun t ↦ SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom t)) hf,
      congrArg (fun t ↦ SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom t)) hf']
  let p := γ ≫ Canon.mapSpace.precomp i R ≫ π
  have hp : endsInclusion ≫ p = endsInclusion ≫ (κ ≫ π') ≫ e.app j := by
    rw [← hek, ← Category.assoc endsInclusion ek, ← hb]
    simp only [p, Category.assoc]
  obtain ⟨M, hM₀, hM₁, hMs⟩ := hloops p ((κ ≫ π') ≫ e.app j)
    (fun v ↦ ⟨SSet.yonedaEquiv (intervalVertex v ≫ κ ≫ π'), by
      rw [← SSet.yonedaEquiv_comp, ← eq_const_yonedaEquiv]
      obtain ⟨c, hc⟩ := exists_comp_endsInclusion v
      rw [← hc, Category.assoc, hp]
      simp only [Category.assoc]⟩)
    hp
  obtain ⟨q, hq, hqi⟩ := exists_edge_over_square hπ γ ek hb M hM₀ (hM₁.trans hek.symm)
    (hMs.trans rfl)
  have hqv : ∀ v : Fin 2, intervalVertex v ≫ q =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom (![f, f'] v)) := fun v ↦ by
    rw [← hγ v]
    obtain ⟨c, hc⟩ := exists_comp_endsInclusion v
    rw [← hc, Category.assoc, hq, ← Category.assoc]
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_homotopy_of_edge q (hqv 0) (hqv 1)
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_homotopy_of_edge κ (hκ 0) (hκ 1)
  refine ⟨H, K, ?_, hH₀, hH₁, hK₀, hK₁⟩
  subst hH hK
  simp only [ek, SSet.yonedaEquiv_symm_comp] at hqi
  exact SSet.yonedaEquiv.symm.injective hqi

end FusionFieldTheory
