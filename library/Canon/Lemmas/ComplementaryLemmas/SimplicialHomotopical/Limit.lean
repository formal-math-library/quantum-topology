import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.Links2.CobarResolution
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.TargetInvariance
import Canon.Lemmas.TangleGeneral.Fibration.Cofree

/-!
# The limit of a cobar construction

The limit of the cobar construction `C(D, D, G)` of a diagram `G` of simplicial sets is the
simplicial set of homotopy coherent natural transformations from the point to `G`.  It respects
pointwise weak equivalences of diagrams of Kan complexes, which limits do not.

## Main results

* `ComplementaryLemmas.cobarCone.isLimit`: the limit.
* `ComplementaryLemmas.isWeakEquivalence_limMap_cobar`: it respects weak equivalences.
* `ComplementaryLemmas.exists_not_isWeakEquivalence_limMap`: the limits of the diagrams themselves do not.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Limits HigherCat
open Published2.CobarResolution
open scoped SSet.modelCategoryQuillen

universe u

namespace ComplementaryLemmas

variable {D : Type} [SmallCategory D] (G : D ⥤ SSet.{u})

/-- The map from the diagram represented by `d` to the constant diagram at the point. -/
def corepresentedToUnit (d : D) :
    corepresented.{u} d ⋙ discrete ⟶ (Functor.const D).obj (𝟙_ SSet.{u}) where
  app _ := toUnit _

/-- The homotopy coherent natural transformations from the point to `G` as a cone over the cobar
construction of `G`. -/
def cobarCone : Cone ((Published3.cobarDiagram D).obj G) where
  pt := coherentNat ((Functor.const D).obj (𝟙_ SSet.{u})) G
  π := { app := fun d => coherentNat.precomp (corepresentedToUnit d) G }

variable {G}

theorem precomp_corepresentedToUnit {K : SSet.{u}}
    (φ : CoherentFamily ((Functor.const D).obj (𝟙_ SSet.{u})) G K) (d : D) {Δ : SimplexCategoryᵒᵖ}
    (x : (𝟙_ SSet.{u}).obj Δ) (k : K.obj Δ) :
    (φ.comap (SSet.yonedaEquiv.symm k)).precomp (corepresentedToUnit d) =
      pull (F := (Functor.const D).obj (𝟙_ SSet.{u})) (d := d) φ x k := by
  funext n σ
  refine hom_ext fun f s t => ?_
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  change (φ n σ).app _ (_, s, (SSet.yonedaEquiv.symm k).app _ (SSet.stdSimplex.objEquiv.symm g)) =
    (φ n σ).app _ (_, s, K.map (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm g)).op k)
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, Equiv.apply_symm_apply]
  rfl

/-- A cone over the cobar construction as a natural transformation with parameters. -/
def coneTransformation (s : Cone ((Published3.cobarDiagram D).obj G)) :
    (Functor.const D).obj (𝟙_ SSet.{u}) ⊗ (Functor.const D).obj s.pt ⟶
      (Published3.cobarDiagram D).obj G :=
  snd _ _ ≫ s.π

theorem pull_ofCobar_coneTransformation (s : Cone ((Published3.cobarDiagram D).obj G)) (d : D)
    {Δ : SimplexCategoryᵒᵖ} (x : (𝟙_ SSet.{u}).obj Δ) (k : s.pt.obj Δ) :
    pull (F := (Functor.const D).obj (𝟙_ SSet.{u})) (d := d) (ofCobar (coneTransformation s)) x k =
      ((s.π.app d).app Δ k).1 :=
  congrArg (fun α : (Functor.const D).obj (𝟙_ SSet.{u}) ⊗ (Functor.const D).obj s.pt ⟶
    (Published3.cobarDiagram D).obj G => ((α.app d).app Δ (x, k)).1)
    (homEquiv.apply_symm_apply (coneTransformation s))

theorem eq_of_precomp_corepresentedToUnit {K : SSet.{u}}
    {φ φ' : CoherentFamily ((Functor.const D).obj (𝟙_ SSet.{u})) G K}
    (h : ∀ d, φ.precomp (corepresentedToUnit d) = φ'.precomp (corepresentedToUnit d)) : φ = φ' := by
  funext n σ
  exact hom_ext fun x s t => congrArg (fun ψ : CoherentFamily (corepresented.{u} σ.left ⋙ discrete)
    G K => val (ψ n σ) (ULift.up (𝟙 σ.left)) s t) (h σ.left)

/-- The homotopy coherent natural transformations from the point to `G` are the limit of the cobar
construction of `G`. -/
def cobarCone.isLimit : IsLimit (cobarCone G) where
  lift s := coherentNat.ofFamily (ofCobar (coneTransformation s)) (isCoherent_ofCobar _)
  fac s d := by
    ext Δ k
    exact Subtype.ext ((precomp_corepresentedToUnit _ d ((toUnit s.pt).app Δ k) k).trans
      (pull_ofCobar_coneTransformation s d _ k))
  uniq s m hm := by
    ext Δ k
    refine Subtype.ext (eq_of_precomp_corepresentedToUnit fun d => ?_)
    refine Eq.trans (congrArg (fun f : s.pt ⟶ coherentNat (corepresented.{u} d ⋙ discrete) G =>
      (f.app Δ k).1) (hm d)) ?_
    exact ((precomp_corepresentedToUnit _ d ((toUnit s.pt).app Δ k) k).trans
      (pull_ofCobar_coneTransformation s d _ k)).symm

/-- The limit of the cobar construction respects pointwise weak equivalences of diagrams of Kan
complexes. -/
theorem isWeakEquivalence_limMap_cobar {G' : D ⥤ SSet.{u}} (β : G ⟶ G')
    (hβ : ∀ d, IsWeakEquivalence (β.app d)) (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hG' : ∀ d, SSet.KanComplex (G'.obj d)) :
    IsWeakEquivalence (lim.map ((Published3.cobarDiagram D).map β)) := by
  let e (F : D ⥤ SSet.{u}) := (limit.isLimit _).conePointUniqueUpToIso (cobarCone.isLimit (G := F))
  obtain ⟨q, hq, h⟩ : ∃ q : (cobarCone G).pt ⟶ (cobarCone G').pt, IsWeakEquivalence q ∧
      ∀ d, q ≫ (cobarCone G').π.app d =
        (cobarCone G).π.app d ≫ ((Published3.cobarDiagram D).map β).app d :=
    ⟨coherentNat.postcomp _ β,
      FurtherTheorems.TangleHypothesis.isWeakEquivalence_postcomp _ β hβ hG hG', fun _ => rfl⟩
  have he : lim.map ((Published3.cobarDiagram D).map β) ≫ (e G').hom = (e G).hom ≫ q := by
    refine (cobarCone.isLimit (G := G')).hom_ext fun d => ?_
    rw [Category.assoc, Category.assoc, h, IsLimit.conePointUniqueUpToIso_hom_comp,
      IsLimit.conePointUniqueUpToIso_hom_comp_assoc]
    exact limMap_π _ d
  refine (isWeakEquivalence_of_isIso (e G').hom).of_comp_right ?_
  rw [he]
  exact (isWeakEquivalence_of_isIso _).comp hq

/-- Limits do not respect pointwise weak equivalences of diagrams of Kan complexes: two different
points of a contractible Kan complex do not meet. -/
theorem exists_not_isWeakEquivalence_limMap :
    ∃ (F G : WalkingCospan ⥤ SSet.{u}) (β : F ⟶ G), (∀ d, IsWeakEquivalence (β.app d)) ∧
      (∀ d, SSet.KanComplex (F.obj d)) ∧ (∀ d, SSet.KanComplex (G.obj d)) ∧
      ¬ IsWeakEquivalence (lim.map β) := by
  let E : SSet.{u} := TangleGeneral.cofree (ULift.{u} Bool)
  let e (b : Bool) : 𝟙_ SSet.{u} ⟶ E := TangleGeneral.cofreeLift fun _ _ => ULift.up b
  have he {K : SSet.{u}} (x : K _⦋0⦌) (f g : K ⟶ 𝟙_ SSet.{u}) : f ≫ e false ≠ g ≫ e true := fun h =>
    Bool.false_ne_true (congrArg ULift.down.{u}
      (congrArg (fun k : K ⟶ E => k.app (op ⦋0⦌) x ⦋0⦌ (𝟙 _)) h))
  have hE : SSet.KanComplex E := TangleGeneral.kanComplex_cofree
  have hU : SSet.KanComplex (𝟙_ SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).2 inferInstance
  have hU' : IsWeakEquivalence (toUnit (𝟙_ SSet.{u})) := by
    rw [toUnit_unique (toUnit _) (𝟙 _)]
    exact isWeakEquivalence_id _
  refine ⟨cospan (e false) (e true), (Functor.const _).obj (𝟙_ _), { app _ := toUnit _ }, ?_, ?_,
    fun _ => hU, fun h => ?_⟩
  · rintro (_ | _ | _)
    · change IsWeakEquivalence (toUnit E)
      rw [toUnit_unique (toUnit E) (terminal.from E ≫ (terminalIsoIsTerminal
        isTerminalTensorUnit).hom)]
      exact (isWeakEquivalence_of_rlp_monomorphisms
        TangleGeneral.rlp_monomorphisms_from_cofree).comp (isWeakEquivalence_of_isIso _)
    exacts [hU', hU']
  · rintro (_ | _ | _)
    exacts [hE, hU, hU]
  · let y : 𝟙_ SSet.{u} ⟶ limit ((Functor.const WalkingCospan).obj (𝟙_ SSet.{u})) :=
      limit.lift _ ⟨_, 𝟙 _⟩
    obtain ⟨z, -⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk (y.app _ PUnit.unit))
    obtain ⟨x, -⟩ := SSet.π₀.mk_surjective z
    exact he x (limit.π (cospan (e false) (e true)) .left)
      (limit.π (cospan (e false) (e true)) .right)
      ((limit.w _ WalkingCospan.Hom.inl).trans (limit.w _ WalkingCospan.Hom.inr).symm)

end ComplementaryLemmas
