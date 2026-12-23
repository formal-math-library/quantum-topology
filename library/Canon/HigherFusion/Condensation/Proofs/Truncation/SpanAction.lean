import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap

/-!
# Actions along spans

A span from a product `A = H ⊗ Q` whose first leg is a levelwise weak equivalence becomes a map
out of `A` after an injective replacement of the target, up to a path of maps. Along such a span a
family over a contractible space of parameters determines the value at a parameter: this is how
the truncation lemma for condensations is applied to composition of arrows, which is only a span.

## Main results

* `HigherFusion.Condensation.exists_map_of_span`
* `HigherFusion.Condensation.isTruncatedMap_id_of_span`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- A homotopy of maps of n-uple simplicial spaces by cylinders gives one by paths. -/
theorem exists_path_of_cylinder {X Z : NUpleSimplicialSpace.{u} n} {f g : X ⟶ Z}
    (C : X ⋙ tensorRight (Δ[1] : SSet.{u}) ⟶ Z) (h₀ : ∀ K, SSet.ι₀ ≫ C.app K = f.app K)
    (h₁ : ∀ K, SSet.ι₁ ≫ C.app K = g.app K) :
    ∃ G : X ⟶ Z ⋙ ihom Δ[1], (∀ K, G.app K ≫ pathSpace.ev (Z.obj K) 0 = f.app K) ∧
      ∀ K, G.app K ≫ pathSpace.ev (Z.obj K) 1 = g.app K := by
  let G : X ⟶ Z ⋙ ihom Δ[1] :=
    { app := fun K => MonoidalClosed.curry (lift (snd Δ[1] (X.obj K)) (fst _ _) ≫ C.app K)
      naturality := fun K L φ => by
        refine (MonoidalClosed.curry_natural_left _ _).symm.trans
          (Eq.trans (congrArg MonoidalClosed.curry ?_) (MonoidalClosed.curry_natural_right _ _))
        have e : Δ[1] ◁ X.map φ ≫ lift (snd Δ[1] (X.obj L)) (fst _ _) =
            lift (snd Δ[1] (X.obj K)) (fst _ _) ≫ (X.map φ ▷ Δ[1]) := by
          ext : 1 <;> simp
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.app L) e).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (C.naturality φ)).trans (Category.assoc _ _ _).symm))) }
  have key : ∀ i K, G.app K ≫ pathSpace.ev (Z.obj K) i =
      lift (𝟙 (X.obj K)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ C.app K := fun i K => by
    rw [pathSpace.comp_ev]
    refine (congrArg (pathSpace.incl _ i ≫ ·) (MonoidalClosed.uncurry_curry _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.app K) ?_))
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [pathSpace.incl]
  refine ⟨G, fun K => (key 0 K).trans ((congrArg (· ≫ C.app K) ?_).trans (h₀ K)),
    fun K => (key 1 K).trans ((congrArg (· ≫ C.app K) ?_).trans (h₁ K))⟩ <;>
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp

/-- A map at one end of a path of maps is a levelwise weak equivalence when the map at the other
end is one. -/
theorem isWeakEquivalence_of_path {X Z : NUpleSimplicialSpace.{u} n} (G : X ⟶ Z ⋙ ihom Δ[1])
    {v v' : X ⟶ Z} (h₀ : ∀ K, G.app K ≫ pathSpace.ev (Z.obj K) 0 = v.app K)
    (h₁ : ∀ K, G.app K ≫ pathSpace.ev (Z.obj K) 1 = v'.app K)
    (kZ : ∀ K, SSet.KanComplex (Z.obj K)) (h : ∀ K, IsWeakEquivalence (v.app K))
    (K : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (v'.app K) := by
  have := kZ K
  have hG : IsWeakEquivalence (G.app K) :=
    (isWeakEquivalence_pathSpace_ev (Z.obj K) 0).of_comp_right (by rw [h₀ K]; exact h K)
  rw [← h₁ K]
  exact hG.comp (isWeakEquivalence_pathSpace_ev _ 1)

/-- A span whose first leg is a levelwise weak equivalence becomes a map into a levelwise weakly
equivalent injectively fibrant space, joined to it by a path of maps. -/
theorem exists_map_of_span {A W R : NUpleSimplicialSpace.{u} n} (w : W ⟶ A)
    (hw : ∀ K, IsWeakEquivalence (w.app K)) (c : W ⟶ R) (hR : IsNFoldSegal R)
    (kR : ∀ K, SSet.KanComplex (R.obj K)) :
    ∃ (R' : NUpleSimplicialSpace.{u} n) (η : R ⟶ R') (a : A ⟶ R') (G : W ⟶ R' ⋙ ihom Δ[1]),
      IsNFoldSegal R' ∧ (∀ K, SSet.KanComplex (R'.obj K)) ∧
        (∀ K, IsWeakEquivalence (η.app K)) ∧
        (∀ K, G.app K ≫ pathSpace.ev (R'.obj K) 0 = (c ≫ η).app K) ∧
        ∀ K, G.app K ≫ pathSpace.ev (R'.obj K) 1 = (w ≫ a).app K := by
  let η := Canon.InjectiveReplacement.unit R
  have hη : ∀ K, IsWeakEquivalence (η.app K) := fun K =>
    (Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit R K)
  have hf : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj R) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant kR
  have hw' : Canon.IsLevelwiseWeakEquivalence w := fun K =>
    (Bridge.isWeakEquivalence_iff _).2 (hw K)
  obtain ⟨q, hq⟩ := ((Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hw' hf)).bijective_mapπ₀.2
      (SSet.π₀.mk (Canon.mapSpace.ofHom (c ≫ η)))
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q
  obtain ⟨a, rfl⟩ := Canon.mapSpace.ofHom_surjective q
  rw [SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom] at hq
  obtain ⟨C, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hf hq.symm
  obtain ⟨G, g₀, g₁⟩ := exists_path_of_cylinder C h₀ h₁
  exact ⟨_, η, a, G, (isNFoldSegal_iff_of_levelwise η kR hf.kanComplex_obj hη).1 hR,
    hf.kanComplex_obj, hη, g₀, g₁⟩

variable {H Q R P E E' W : NUpleSimplicialSpace.{u} n}

/-- The value at a parameter, through a contractible space of parameters, of a map out of a
product. -/
theorem actionAt_eq_lift_toObj (a : H ⊗ Q ⟶ R) (cP : P ⟶ H) (p : P.Obj) :
    actionAt a (objMap cP p) = lift (toObj Q p) (𝟙 Q) ≫ (cP ▷ Q) ≫ a := by
  rw [actionAt, ← Category.assoc, lift_whiskerRight, toObj_comp]

/-- A pairing with a contractible space is a levelwise weak equivalence when its second
component is one. -/
theorem isWeakEquivalence_lift_app (t : P ⟶ (Functor.const _).obj Δ[0])
    (ht : ∀ K, IsWeakEquivalence (t.app K)) (s : E ⟶ P) (q : E ⟶ Q)
    (hq : ∀ K, IsWeakEquivalence (q.app K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((lift s q).app K) :=
  (isWeakEquivalence_snd_app_of_toPoint t ht K).of_comp_right
    (by rw [← NatTrans.comp_app, lift_snd]; exact hq K)

/-- **Condensates of truncated spaces along a span.** Let `H ⊗ Q` be compared with `R` by the
span `(w, c)`. Suppose that over a contractible space of parameters at `u` the span has a
truncated value, over one at `e` an invertible one, and that `u` condenses onto `e`. Then the
identity of `Q` is truncated. -/
theorem isTruncatedMap_id_of_span (hH : IsNFoldSegal H) (hQ : IsNFoldSegal Q)
    (hR : IsNFoldSegal R) (kH : ∀ K, SSet.KanComplex (H.obj K))
    (kQ : ∀ K, SSet.KanComplex (Q.obj K)) (kR : ∀ K, SSet.KanComplex (R.obj K))
    (kE : ∀ K, SSet.KanComplex (E.obj K)) (w : W ⟶ H ⊗ Q) (hw : ∀ K, IsWeakEquivalence (w.app K))
    (c : W ⟶ R) (kP : ∀ K, SSet.KanComplex (P.obj K)) (t : P ⟶ (Functor.const _).obj Δ[0])
    (ht : ∀ K, IsWeakEquivalence (t.app K)) (cP : P ⟶ H) (p : P.Obj) (j : E ⟶ W) (s : E ⟶ P)
    (q : E ⟶ Q) (hq : ∀ K, IsWeakEquivalence (q.app K)) (hj : j ≫ w = lift (s ≫ cP) q)
    (hc : IsTruncatedMap (j ≫ c)) {P' : NUpleSimplicialSpace.{u} n}
    (t' : P' ⟶ (Functor.const _).obj Δ[0])
    (ht' : ∀ K, IsWeakEquivalence (t'.app K)) (cP' : P' ⟶ H) (p' : P'.Obj) (j' : E' ⟶ W)
    (s' : E' ⟶ P') (q' : E' ⟶ Q) (hq' : ∀ K, IsWeakEquivalence (q'.app K))
    (hj' : j' ≫ w = lift (s' ≫ cP') q') (hc' : ∀ K, IsWeakEquivalence ((j' ≫ c).app K))
    (hue : Condenses H (objMap cP p) (objMap cP' p')) : IsTruncatedMap (𝟙 Q) := by
  obtain ⟨R', η, a, G, hR', kR', hη, hG₀, hG₁⟩ := exists_map_of_span w hw c hR kR
  have kPQ : ∀ {P : NUpleSimplicialSpace.{u} n}, (∀ K, SSet.KanComplex (P.obj K)) →
      ∀ K, SSet.KanComplex ((P ⊗ Q).obj K) := fun kP K => by
    have := kP K
    have := kQ K
    exact kanComplex_tensor _ _
  refine isTruncatedMap_id_of_condenses a hH hQ hR' kH kQ kR' hue (fun K => ?_) ?_
  · have h : ∀ L, IsWeakEquivalence ((lift s' q' ≫ (cP' ▷ Q) ≫ a).app L) := by
      rw [← Category.assoc, lift_whiskerRight, ← hj', Category.assoc]
      refine isWeakEquivalence_of_path (j' ≫ G) (v := (j' ≫ c) ≫ η)
        (fun L => ?_) (fun L => ?_) kR' fun L => (hc' L).comp (hη L)
      · rw [NatTrans.comp_app, Category.assoc, hG₀ L]; rfl
      · rw [NatTrans.comp_app, Category.assoc, hG₁ L]; rfl
    have h' : ∀ L, IsWeakEquivalence (((cP' ▷ Q) ≫ a).app L) := fun L =>
      (isWeakEquivalence_lift_app t' ht' s' q' hq' L).of_comp_left (h L)
    rw [actionAt_eq_lift_toObj]
    exact (isWeakEquivalence_lift_app t' ht' _ _
      (fun L => isWeakEquivalence_id (Q.obj L)) K).comp (h' K)
  · have h : IsTruncatedMap (lift s q ≫ (cP ▷ Q) ≫ a) := by
      rw [← Category.assoc, lift_whiskerRight, ← hj, Category.assoc]
      refine IsTruncatedMap.of_path (j ≫ G) (v := (j ≫ c) ≫ η) (fun L => ?_) (fun L => ?_) kR'
        (hc.postcomp η)
      · rw [NatTrans.comp_app, Category.assoc, hG₀ L]; rfl
      · rw [NatTrans.comp_app, Category.assoc, hG₁ L]; rfl
    rw [actionAt_eq_lift_toObj]
    exact (h.of_precomp kE (kPQ kP) kR' (isWeakEquivalence_lift_app t ht s q hq)).precomp _

end HigherFusion.Condensation
