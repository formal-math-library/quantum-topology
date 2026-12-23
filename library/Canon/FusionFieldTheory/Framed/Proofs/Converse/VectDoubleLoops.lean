/-
The loops of loops of a presented 3-category of finite tensor categories at vector spaces.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.DoubleLoops
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.Lemmas.FusionFieldTheory.Converse.VectInvertible
import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty

/-!
# Loops of loops at the object of vector spaces

In a complete fold Segal space the loops of loops of objects at `x` are the invertible
endomorphisms of the identity of `x`. In a presentation of the 3-category of finite tensor
categories those of the label of the regular bimodule category of vector spaces are labelled by
invertible endofunctors, which are all isomorphic to the identity; so the loops of loops at the
object of vector spaces are connected.

* `FusionFieldTheory.Converse.loopsConnected_idPoint_pairs_vect`: the statement for pairs.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HomotopicalAlgebra SSet.modelCategoryQuillen TensorCat

namespace FusionFieldTheory.Converse

variable {n : ℕ} {X : NUpleSimplicialSpace.{w} (n + 1)}

/-- The space of objects is the bottom level of the simplicial space of the levels
`(m, 0, …, 0)`. -/
theorem isIso_core_to_zeroSlice :
    IsIso (X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) := by
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  have h₁ : g ≫ toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) = 𝟙 _ := hom_zeroIndex_ext _ _
  have h₂ : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ g = 𝟙 _ := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  have : IsIso (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))) := ⟨g, h₂, h₁⟩
  infer_instance

/-- In a complete fold Segal space the loops of loops of objects at `x` are connected when the
loops of arrows at the identity of `x` are. -/
theorem loopsConnected_constLoop_core (hX : IsCompleteNFoldSegal X) {x : X.Obj}
    (h : LoopsConnected (X.homSpace x x).core (X.idHom x)) :
    LoopsConnected _ (constLoop X.core x) := by
  let t : X.core ⟶ X.zeroSlice _⦋0⦌ := X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  have : IsIso t := isIso_core_to_zeroSlice
  have : SSet.KanComplex X.core := hX.2.1 _
  have hZ := isCompleteSegalSpace_zeroSlice hX
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hZ.1.1 0
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback (SSet.const x : Δ[0] ⟶ X.core) (SSet.const x : Δ[0] ⟶ X.core)
  have := kanComplex_hoPullback (SSet.const (X.objZero x) : Δ[0] ⟶ X.zeroSlice _⦋0⦌)
    (SSet.const (X.objZero x) : Δ[0] ⟶ X.zeroSlice _⦋0⦌)
  refine (loopsConnected_iff_of_isWeakEquivalence _
    (isWeakEquivalence_loopsMap t (isWeakEquivalence_of_isIso t) (e' := X.objZero x) rfl)
    (loopsMap_constLoop t rfl)).2 (loopsConnected_constLoop _ _ hZ ?_)
  rwa [idHom_eq_idPoint] at h

/-- When all invertible endomorphisms of an object of a complete fold Segal space are one, the
loops of objects there are connected. -/
theorem loopsConnected_core (hX : IsCompleteNFoldSegal X) {x : X.Obj}
    (h : ∀ a : (X.homSpace x x).Obj, IsIso (hoCat.homMk a) →
      hoCat.homMk a = 𝟙 (hoCat.mk x)) :
    LoopsConnected X.core x := by
  let t : X.core ⟶ X.zeroSlice _⦋0⦌ := X.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  have : IsIso t := isIso_core_to_zeroSlice
  have : SSet.KanComplex X.core := hX.2.1 _
  have hZ := isCompleteSegalSpace_zeroSlice hX
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hZ.1.1 0
  have : SSet.KanComplex (X.zeroSlice _⦋1⦌) := hZ.1.1 1
  have : SSet.KanComplex (Δ[0] : SSet.{w}) := kanComplex_stdSimplex_zero
  refine (loopsConnected_iff_of_isWeakEquivalence t (isWeakEquivalence_of_isIso t)
    (e' := X.objZero x) rfl).2 ?_
  refine (Equiv.ofBijective _ (Core.isWeakEquivalence_pathToInvArrow X.zeroSlice (X.objZero x)
    (X.objZero x) hZ).bijective_mapπ₀).subsingleton_congr.2 ⟨fun c d => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective d
  let i := Core.invMapInclusion X.zeroSlice (X.objZero x) (X.objZero x)
  have one : ∀ u : (Core.invMapSpace X.zeroSlice (X.objZero x) (X.objZero x)) _⦋0⦌,
      hoCat.homMk (x := x) (y := x) (i.app (op ⦋0⦌) u) = 𝟙 (hoCat.mk x) := fun u => by
    have hu := (Core.exists_invMapInclusion_eq_iff _ _ _ (i.app (op ⦋0⦌) u)).1 ⟨u, rfl⟩
    obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, e⟩ :=
      mapSpace.exists_eq_pathPoint X.zeroSlice (SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) u))
    have he : i.app (op ⦋0⦌) u =
        SSet.yonedaEquiv (mapSpace.pathPoint X.zeroSlice a p q hp₀ hp₁ hq₀ hq₁) :=
      (Equiv.apply_symm_apply _ _).symm.trans (congrArg SSet.yonedaEquiv e)
    have ha : (hoPullback.fst _ _ : mapSpace X.zeroSlice (X.objZero x) (X.objZero x) ⟶ _).app
        (op ⦋0⦌) (i.app (op ⦋0⦌) u) = a := by
      rw [he]
      exact (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg _ (hoPullback.mk_fst _ _ _ _ _)).trans (SSet.yonedaEquiv_const _))
    rw [ha] at hu
    obtain ⟨hr, hl⟩ := (isInvertible_iff_pathPoint X.zeroSlice hZ.1.1 a p q hp₀ hp₁ hq₀ hq₁).1 hu
    rw [← he] at hr hl
    obtain ⟨g, hg⟩ := hoCat.exists_homMk_comp_eq_id X (x := x) (y := x) (i.app (op ⦋0⦌) u) hr
    obtain ⟨g', hg'⟩ := hoCat.exists_comp_homMk_eq_id X (x := x) (y := x) (i.app (op ⦋0⦌) u) hl
    refine h _ ⟨g, hg, ?_⟩
    rwa [show g = g' by
      rw [← Category.id_comp g, ← hg', Category.assoc, hg, Category.comp_id]]
  have hπ := π₀_mk_eq_of_homMk_eq hX ((one v).trans (one v').symm)
  have hi : Mono i := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms _)
    (Core.isPullback_invMapInclusion _ _ _).flip
    (MorphismProperty.monomorphisms.infer_property (invSpace X.zeroSlice).ι)
  have : Fibration i := Core.fibration_invMapInclusion _ _ _ hZ.1.1
  have := kanComplex_tensor (X.zeroSlice _⦋0⦌) (X.zeroSlice _⦋0⦌)
  have : SSet.KanComplex (mapSpace X.zeroSlice (X.objZero x) (X.objZero x)) :=
    kanComplex_hoPullback _ _
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hπ
  obtain ⟨y, hy, hyγ⟩ := Canon.exists_lift_edge i v 1 γ.edge γ.src_eq
  refine SSet.π₀.sound (SSet.Edge.mk y hy ?_)
  have : Function.Injective (i.app (op ⦋0⦌)) := fun p p' e => by
    have : SSet.yonedaEquiv.symm p = SSet.yonedaEquiv.symm p' := by
      rw [← cancel_mono i, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, e]
    exact SSet.yonedaEquiv.symm.injective this
  exact this ((SSet.δ_naturality_apply _ 0 y).trans ((congrArg _ hyγ).trans γ.tgt_eq))

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

include P in
/-- In a presentation the loops of arrows at the identity of the object of vector spaces are
connected. -/
theorem loopsConnected_idHom_vect :
    LoopsConnected ((A.obj (1 : ℕ)).homSpace (P.obj (FinTensorCat.vect k))
        (P.obj (FinTensorCat.vect k))).core
      ((A.obj (1 : ℕ)).idHom (P.obj (FinTensorCat.vect k))) := by
  have hH := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k)
  have : SSet.KanComplex
      (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k))).core :=
    hH.2.1 _
  refine LoopsConnected.congr
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hH _ _).1 (P.one_regular _))
    (loopsConnected_core hH fun a ha => ?_)
  obtain ⟨f, hf⟩ := exists_twoClass_eq P (hoCat.homMk a)
  rw [← hf] at ha ⊢
  obtain ⟨g, ⟨e⟩, -⟩ := (isIso_twoClass_iff P f).1 ha
  rw [(twoClass_eq_iff P).2 (nonempty_iso_id_of_comp_iso_id e), twoClass_id]

include P in
/-- In a presentation the loops of loops of pairs of objects at the pair of the object of vector
spaces with itself are connected. -/
theorem loopsConnected_idPoint_pairs_vect :
    LoopsConnected _ (mapSpace.idPoint
      ((Functor.const SimplexCategoryᵒᵖ).obj ((A.obj (1 : ℕ)).core ⊗ (A.obj (1 : ℕ)).core))
      ((P.obj (FinTensorCat.vect k), P.obj (FinTensorCat.vect k)) :
        ((A.obj (1 : ℕ)).core ⊗ (A.obj (1 : ℕ)).core) _⦋0⦌)) := by
  have hX := P.complete
  have : SSet.KanComplex (A.obj (1 : ℕ)).core := hX.2.1 _
  have := kanComplex_tensor (A.obj (1 : ℕ)).core (A.obj (1 : ℕ)).core
  exact loopsConnected_idPoint_const (K := (A.obj (1 : ℕ)).core ⊗ (A.obj (1 : ℕ)).core)
    (loopsConnected_constLoop_prod (K := (A.obj (1 : ℕ)).core) (K' := (A.obj (1 : ℕ)).core)
      (loopsConnected_constLoop_core hX (loopsConnected_idHom_vect P))
      (loopsConnected_constLoop_core hX (loopsConnected_idHom_vect P)))

end FusionFieldTheory.Converse
