import Canon.AlgebraicGeometry.Prestack.ShvCat
import Canon.InfinityCat.UnitVertex
import Canon.Lemmas.ComplementaryLemmas.ShvCat.RegularModules
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModules.RegularEdges

/-!
# The structure sheaf of categories

A map of commutative algebras takes the source, as a module over itself, to the target by base
change.  So the modules over the algebras of the points of a prestack, as categories on which they
act themselves, form a sheaf of categories.

## Main results

* `ComplementaryLemmas.isCoCartesianEdge_regularModules`: the base change of an algebra.
* `ComplementaryLemmas.exists_structureSheaf`: the structure sheaf, a unit for the tensor product.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas

section

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- Over the empty set a map of modules is determined by the map of algebras. -/
theorem eq_of_proj_eq {x y : (commutativeModules q) _⦋1⦌} {f : (commutativeAlgebras q) _⦋1⦌}
    (hx : (commutativeModules.proj q).app _ x = (f, NFin.{u}.σ 0 (NFin.pt 0)))
    (hy : (commutativeModules.proj q).app _ y = (f, NFin.{u}.σ 0 (NFin.pt 0))) : x = y := by
  have hf : CommutativeModuleSimplex.algebra (q := q) x = CommutativeModuleSimplex.algebra y :=
    yonedaEquiv.injective (congrArg Prod.fst (hx.trans hy.symm))
  have hc (z : (commutativeModules q) _⦋1⦌)
      (hz : (commutativeModules.proj q).app _ z = (f, NFin.{u}.σ 0 (NFin.pt 0))) :
      CommutativeModuleSimplex.chain z = SSet.const (NFin.pt 0) :=
    yonedaEquiv.injective ((congrArg Prod.snd hz).trans
      (const_app_one (A := Δ[1]) _ (stdSimplex.objEquiv.symm (𝟙 _))).symm)
  refine CommutativeModuleSimplex.ext ((hc x hx).trans (hc y hy).symm) hf fun Δ p p' hp => ?_
  have hnull : p.1.2 ∈ semiInertArrows.null.obj Δ := fun i j => by
    have e := Functor.congr_obj (p.2.symm.trans (congrArg (fun ψ => ψ.app Δ p.1.1) (hc x hx))) i
    exact (Fin.cast (congrArg FinPtd.card e) j).elim0
  rw [CommutativeModuleSimplex.map_null _ Δ p hnull,
    CommutativeModuleSimplex.map_null _ Δ p' (hp ▸ hnull), hf, hp]

variable [IsSymmetricMonoidal q] (h : IsCoCartesianFibration (commutativeModules.proj q))
include h

/-- The edges of one algebra in its modules are coCartesian. -/
theorem isCoCartesianEdge_regularModules_σ (A : (commutativeAlgebras q) _⦋0⦌) (g : NFin.{u} _⦋1⦌) :
    IsCoCartesianEdge (commutativeModules.proj q)
      ((regularModules q).app _ ((commutativeAlgebras q).σ 0 A, g)) := by
  have sq := commutativeModulesOver.isPullback_proj q A
  have e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (lift_const_regularModules q A) (op ⦋1⦌)) g
  have e' : (SSet.const A : NFin.{u} ⟶ _).app (op ⦋1⦌) g = (commutativeAlgebras q).σ 0 A :=
    const_app_one A g
  refine (congrArg (IsCoCartesianEdge _)
    ((congrArg (fun a => (regularModules q).app (op ⦋1⦌) (a, g)) e').symm.trans e)).mpr ?_
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback h sq _).2
    (commutativeModulesOver.isCoCartesianEdge_regularAlgebra A (h.of_isPullback sq) g)

/-- **The edges of regular modules are coCartesian,** if the modules form a coCartesian fibration:
the base change of an algebra is the other algebra. -/
theorem isCoCartesianEdge_regularModules (e : (commutativeAlgebras q ⊗ NFin.{u}) _⦋1⦌) :
    IsCoCartesianEdge (commutativeModules.proj q) ((regularModules q).app _ e) := by
  obtain ⟨f, g⟩ := e
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective g
  let R := regularModules q
  have hp (n) (x) : (commutativeModules.proj q).app n (R.app n x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (regularModules_proj q) n) x
  have face {i : Fin 3} {a : (commutativeAlgebras q) _⦋2⦌} {a'} {b : NFin.{u} _⦋2⦌} {b'}
      (ha : (commutativeAlgebras q).δ i a = a') (hb : NFin.{u}.δ i b = b') :
      IsCoCartesianEdge (commutativeModules.proj q) (R.app _ (a', b')) ↔
        IsCoCartesianEdge (commutativeModules.proj q)
          ((commutativeModules q).δ i (R.app _ (a, b))) := by
    subst ha hb
    exact iff_of_eq (congrArg _ (δ_naturality_apply R i (a, b)))
  have h₀ : IsCoCartesianEdge (commutativeModules.proj q)
      (R.app _ (f, NFin.{u}.σ 0 (NFin.pt 0))) := by
    obtain ⟨e, -, he, hc⟩ := h.2 (R.app _ ((commutativeAlgebras q).δ 1 f, NFin.pt 0))
      (f, NFin.{u}.σ 0 (NFin.pt 0)) ((Prod.ext rfl (δ_comp_σ_succ_apply (S := NFin.{u}) 0 _)).trans
        (hp _ _).symm)
    exact eq_of_proj_eq he (hp _ _) ▸ hc
  let o : FinPtd.of.{u} 0 ⟶ a := fun i => i.elim0
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (commutativeAlgebras q) := quasicategory_inf_fullSubcomplex _ _
  have := quasicategory_tensorObj (commutativeAlgebras q) NFin.{u}
  let l : NFin.{u} _⦋1⦌ := ComposableArrows.mk₁ (o ≫ g)
  have hl : NFin.{u}.δ 2 (NFin.{u}.σ 0 l) = NFin.{u}.σ 0 (NFin.pt 0) :=
    (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) l).trans
      (congrArg (NFin.{u}.σ 0) (ComposableArrows.ext₀ rfl))
  have f₁ := face (i := 1) (δ_comp_σ_self'_apply (i := 1) rfl f)
    (δ_comp_σ_succ'_apply (i := 0) rfl l)
  have f₂ := face (i := 2) (δ_comp_σ_succ'_apply (i := 1) rfl f) hl
  have f₀ := face (i := 0) (δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f)
    (δ_comp_σ_self'_apply (i := 0) rfl l)
  have h₁ : IsCoCartesianEdge (commutativeModules.proj q) (R.app _ (f, l)) :=
    f₁.2 (IsCoCartesianEdge.long_of_triangle h.1 _ (f₂.1 h₀)
      (f₀.1 (isCoCartesianEdge_regularModules_σ h _ _)))
  have g₁ := face (i := 1) (δ_comp_σ_succ'_apply (i := 0) rfl f) (nerve.δ₁_mk₂_eq o g)
  have g₂ := face (i := 2) (δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) f)
    (nerve.δ₂_mk₂_eq o g)
  have g₀ := face (i := 0) (δ_comp_σ_self'_apply (i := 0) rfl f) (nerve.δ₀_mk₂_eq o g)
  exact g₀.2 (IsCoCartesianEdge.second_of_triangle h.1 _
    (g₂.1 (isCoCartesianEdge_regularModules_σ h _ _)) (g₁.1 h₁))

end

/-- **The structure sheaf:** the modules over the algebras of the points, as categories on which
they act themselves, form a sheaf of categories, which is a unit for the tensor product. -/
theorem exists_structureSheaf {k : Type u} [CommRing k] (Q : ModuleFunctor k) (Y : Prestack k)
    [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    (hM : IsCoCartesianFibration (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ O : (ShvCat Q Y : SSet.{u + 2}) _⦋0⦌, IsUnitVertex (shvCatProj Q Y) O.1 ∧
      ShvCat.family O =
        lift (SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor)
          (SSet.const (NFin.pt 1)) ≫ regularModules PrLTensor.proj := by
  let K := SSet.uliftFunctor.{u + 2, u + 1}.obj (simplicialPointsOf Y)
  let a := SSet.uliftFunctor.{u + 2, u + 1}.map (simplicialPointsOf.algebra Y) ≫ Q.functor
  have : InnerFibration PrLTensor.proj.{u, u + 1} := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 2} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (commutativeAlgebras PrLTensor.proj.{u, u + 1}) :=
    quasicategory_inf_fullSubcomplex _ _
  have := quasicategory_tensorObj (commutativeAlgebras PrLTensor.proj.{u, u + 1}) NFin.{u + 2}
  obtain ⟨S, hS, hS'⟩ := exists_hom_coCartesianFamilies
    (q := commutativeModules.proj PrLTensor.proj.{u, u + 1}) (g := a ▷ NFin.{u + 2})
    (a ▷ NFin.{u + 2} ≫ regularModules PrLTensor.proj) (𝟙 _)
    (by rw [Category.assoc, regularModules_proj]; simp)
    fun e y => isCoCartesianEdge_regularModules hM _
  have hp : S.app _ (NFin.pt 1) ∈ (ShvCat Q Y).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hS' _) _)
  refine ⟨⟨_, hp⟩, ⟨S.app _ (NFin.fold 0).edge, ?_, ?_, ?_⟩, ?_⟩
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hS' _) _
  · refine (hM.isCoCartesianEdge_familiesProj_iff _).2 fun y => ?_
    have e := congrArg (fun φ : K ⊗ NFin.{u + 2} ⟶ _ => φ.app _ (K.σ 0 y, (NFin.fold 0).edge))
      ((uncurry_eq_familiesMap S).symm.trans hS)
    exact (congrArg (IsCoCartesianEdge _) e).mpr (isCoCartesianEdge_regularModules hM _)
  · exact ((NFin.fold 0).map S).tgt_eq
  · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (S ≫ (shvCatTensor Q Y).ι ≫ fst _ _)
      (NFin.pt 1)).trans ?_
    refine (congrArg (lift (𝟙 _) (SSet.const _) ≫ ·) hS).trans ?_
    rw [← Category.assoc, lift_whiskerRight, Category.id_comp]

end ComplementaryLemmas

end
