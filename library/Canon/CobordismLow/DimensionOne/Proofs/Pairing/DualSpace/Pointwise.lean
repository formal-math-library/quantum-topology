import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.EdgeImage
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerComplete
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerEval
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Realize
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Isomorphisms of a power are the pointwise ones

In the homotopy category of a power of a complete Segal space by a simplicial set, a morphism is
invertible as soon as its values at the vertices are: its arrow is then a family of invertible
arrows, which by completeness is homotopic to a family of identities, and invertibility only
depends on the component.

## Main results

* `CobordismLow.DimensionOne.isIso_of_forall_evalPower`: the criterion.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLow.DimensionOne

variable {K : SSet.{0}}

/-- A morphism in the homotopy category of a Segal space is, between paths of objects, the class
of an arrow. -/
theorem exists_homOfEdge_eq {X : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (X.zeroSlice _⦋1⦌)]
    [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌)] [SSet.KanComplex (X.zeroSlice _⦋2⦌)]
    [SSet.KanComplex (X.zeroSlice _⦋0⦌ ⊗ (X.zeroSlice _⦋0⦌ ⊗ X.zeroSlice _⦋0⦌))]
    (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj} (φ : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) (x' y' : X.Obj)
      (hs : edgeSource X.zeroSlice e = X.objZero x') (ht : edgeTarget X.zeroSlice e = X.objZero y')
      (a : hoCat.mk x' ≅ hoCat.mk x) (b : hoCat.mk y ≅ hoCat.mk y'),
      hoCat.homOfEdge e hs ht = a.hom ≫ φ ≫ b.hom := by
  let V := X.zeroSlice
  have := hX.1 0
  obtain ⟨c, hc⟩ := (classHom_bijective hX x y).2 φ
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, ht⟩ :=
    mapSpace.exists_eq_pathPoint V (SSet.yonedaEquiv.symm t)
  obtain rfl : t = SSet.yonedaEquiv (mapSpace.pathPoint V e P Q hP₀ hP₁ hQ₀ hQ₁) :=
    SSet.yonedaEquiv.symm_apply_eq.1 ht
  obtain ⟨x', hx'⟩ := objZero_surjective _ (edgeSource V e)
  obtain ⟨y', hy'⟩ := objZero_surjective _ (edgeTarget V e)
  rw [← hx'] at hP₀
  rw [← hy'] at hQ₀
  obtain ⟨P', p₀, p₁, hPP, hPP'⟩ := exists_pathHom_inv hX P hP₀ hP₁
  obtain ⟨Q', q₀, q₁, hQQ, hQQ'⟩ := exists_pathHom_inv hX Q hQ₀ hQ₁
  refine ⟨e, x', y', hx'.symm, hy'.symm, ⟨pathHom P hP₀ hP₁, _, hPP, hPP'⟩,
    ⟨pathHom Q' q₀ q₁, _, hQQ', hQQ⟩, ?_⟩
  have conj := pathHom_comp_classHom hX P Q hP₀ hP₁ hQ₀ hQ₁
    (SSet.π₀.mk (mapSpace.point V e hx'.symm hy'.symm))
  rw [HoPoint.pathEquiv_mk_point_eq e hx'.symm hy'.symm P Q hP₀ hP₁ hQ₀ hQ₁, hc,
    classHom_mk_point] at conj
  rw [reassoc_of% conj, hQQ, Category.comp_id]

/-- In a power of a complete Segal space an arrow is invertible when its values at the vertices
are: it is then homotopic to a family of identities. -/
theorem isInvertible_ihomVertex {V : SimplicialObject SSet.{0}} (hV : IsCompleteSegalSpace V)
    (hP : ∀ n : ℕ, SSet.KanComplex ((ihom K).obj (V _⦋n⦌))) (u : K ⟶ V _⦋1⦌)
    (hu : ∀ k : K _⦋0⦌, IsInvertible V (u.app (op ⦋0⦌) k)) :
    IsInvertible (V ⋙ ihom K) (Canon.ihomVertex u) := by
  have := hV.1.1 0
  have := hV.1.1 1
  let v : K ⟶ (invSpace V : SSet.{0}) := SSet.Subcomplex.lift u (range_le_invSpace u hu)
  have := kanComplex_invSpace hV.1.1
  obtain ⟨c, -, hc⟩ := exists_homotopyInverse_of_isWeakEquivalence hV.2
  have hcl : HomotopyClass.mk ((v ≫ c) ≫ V.σ 0) = HomotopyClass.mk u := by
    have h' := HomotopyClass.mk_comp_congr_left
      (HomotopyClass.mk_comp_congr_right v hc) (invSpace V).ι
    rw [Category.comp_id, SSet.Subcomplex.lift_ι, Category.assoc, Category.assoc,
      toInvSpace_ι] at h'
    rwa [Category.assoc]
  have hπ : SSet.π₀.mk (Canon.ihomVertex ((v ≫ c) ≫ V.σ 0)) = SSet.π₀.mk (Canon.ihomVertex u) :=
    congrArg Bridge.toMappingComponent hcl
  have hdeg : IsInvertible (V ⋙ ihom K) (Canon.ihomVertex ((v ≫ c) ≫ V.σ 0)) := by
    rw [← ihom_map_ihomVertex]
    exact isInvertible_degenerate (V ⋙ ihom K) (Canon.ihomVertex (v ≫ c))
  exact (isInvertible_congr_of_π₀_mk_eq hP hπ).1 hdeg

/-- Evaluation at a vertex carries an arrow of a power to its value. -/
theorem app_evalPower_ihomVertex (G : Diagram) (d : Index) (k : K _⦋0⦌)
    (u : K ⟶ G.obj d) :
    ((evalPower G k).app d).app (op ⦋0⦌) (Canon.ihomVertex u) = u.app (op ⦋0⦌) k :=
  Canon.evalVertex_ihomVertex u k

/-- In the homotopy category of a power a morphism is invertible when its values at the vertices
are. -/
theorem isIso_of_forall_evalPower {G : Diagram} (hG : Canon.IsInjectivelyFibrant G)
    (hA : IsSymmetricMonoidalComplete (levelsOf G)) {m : SegalGamma}
    {T T' : hoCat ((levelsOf (G ⋙ ihom K)).obj m)} (Φ : T ⟶ T')
    (h : ∀ k : K _⦋0⦌,
      IsIso ((hoCat.map ((Functor.curry.map (evalPower G k)).app m)).map Φ)) :
    IsIso Φ := by
  obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 T
  obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 T'
  have hX : IsSegalSpace ((levelsOf (G ⋙ ihom K)).obj m).zeroSlice :=
    (isCompleteSegalSpace_zeroSlice
      ((Local.isSymmetricMonoidalComplete_curry_power hG hA K).2 m)).1
  have hY := isCompleteSegalSpace_zeroSlice (hA.2 m)
  have := hX.1 0
  have := hX.1 1
  have := hX.1 2
  have := kanComplex_tensor (((levelsOf (G ⋙ ihom K)).obj m).zeroSlice _⦋0⦌)
    (((levelsOf (G ⋙ ihom K)).obj m).zeroSlice _⦋0⦌)
  have := kanComplex_tensor (((levelsOf (G ⋙ ihom K)).obj m).zeroSlice _⦋0⦌)
    (((levelsOf (G ⋙ ihom K)).obj m).zeroSlice _⦋0⦌ ⊗
      ((levelsOf (G ⋙ ihom K)).obj m).zeroSlice _⦋0⦌)
  obtain ⟨e, x', y', hs, ht, a, b, he⟩ := exists_homOfEdge_eq hX Φ
  obtain ⟨u, hu'⟩ := Canon.ihomVertex_surjective
    (e : ((ihom K).obj (((levelsOf G).obj m).zeroSlice _⦋1⦌)) _⦋0⦌)
  have hu : ∀ k : K _⦋0⦌, IsInvertible ((levelsOf G).obj m).zeroSlice (u.app (op ⦋0⦌) k) := by
    intro k
    let f := (Functor.curry.map (evalPower G k)).app m
    obtain ⟨h₁, h₂, h'⟩ := hoCat.exists_map_homOfEdge_eq f e hs ht
    have := h k
    have hi : IsIso ((hoCat.map f).map (hoCat.homOfEdge e hs ht)) := by
      rw [he, Functor.map_comp, Functor.map_comp]
      infer_instance
    rw [h'] at hi
    have hi' := hoCat.isInvertible_of_isIso_homOfEdge _ hY.1 _ h₁ h₂ hi
    subst hu'
    exact (app_evalPower_ihomVertex G _ k u) ▸ hi'
  subst hu'
  have hi := hoCat.isIso_homOfEdge_of_isInvertible _ _ hs ht (isInvertible_ihomVertex hY hX.1 u hu)
  rw [he] at hi
  have := IsIso.of_isIso_comp_left a.hom (Φ ≫ b.hom)
  exact IsIso.of_isIso_comp_right Φ b.hom

end CobordismLow.DimensionOne
