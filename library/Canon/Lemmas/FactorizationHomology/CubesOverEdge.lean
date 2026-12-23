import Canon.FactorizationHomology.ChiralHomology
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Edges among the cubes over a framed manifold

A triangle with last vertex `x` gives an edge of the fat slice over `x`, from its first vertex to
its middle one.  So a rectilinear embedding of unions of cubes, followed by a framed embedding
in a manifold, gives an edge of the cubes over the manifold.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A triangle gives an edge of the fat slice over its last vertex, whose projection is the face
opposite to this vertex. -/
theorem altSliceOver.exists_edge_of_triangle {W : SSet.{u}} {x : W _⦋0⦌} (T : W _⦋2⦌)
    (hx : W.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op T = x) :
    ∃ e : (altSliceOver (yonedaEquiv.symm x)) _⦋1⦌,
      (altSliceOver.forget (yonedaEquiv.symm x)).app _ e = W.δ 2 T := by
  subst hx
  let m : Fin (1 + 1) × Fin (1 + 1) →o Fin (2 + 1) :=
    ⟨fun p => if p.2 = 1 then 2 else p.1.castSucc, by decide⟩
  let E : (Δ[1] ⊗ Δ[0]) ⊗ Δ[1] ⟶ W :=
    (fst Δ[1] Δ[0] ▷ Δ[1]) ≫ mapOfPair m ≫ yonedaEquiv.symm T
  let e : Δ[1] ⟶ W := SSet.stdSimplex.δ 2 ≫ yonedaEquiv.symm T
  have h₀ : ι₀ ≫ E = fst _ _ ≫ e := by
    have h : ι₀ ≫ (fst Δ[1] Δ[0] ▷ Δ[1]) ≫ mapOfPair.{u} m = fst _ _ ≫ SSet.stdSimplex.δ 2 := by
      ext d ⟨a, b⟩
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      have key : ∀ z : Fin 2, m (z, 0) = Fin.succAbove 2 z := by decide
      exact congrArg Fin.val (key _)
    exact congrArg (fun φ => φ ≫ yonedaEquiv.symm T) h
  have h₁ : ι₁ ≫ E = snd _ _ ≫ yonedaEquiv.symm (W.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op T) := by
    have h : ι₁ ≫ (fst Δ[1] Δ[0] ▷ Δ[1]) ≫ mapOfPair.{u} m =
        snd _ _ ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) := by
      ext d ⟨a, b⟩
      apply SSet.stdSimplex.objEquiv.injective
      ext i
      rfl
    rw [← SSet.yonedaEquiv_symm_naturality_left]
    exact congrArg (fun φ => φ ≫ yonedaEquiv.symm T) h
  refine ⟨(altSliceOver.lift E e h₀ h₁).app _ (SSet.yonedaEquiv (𝟙 _)), ?_⟩
  have := altSliceOver.lift_forget E e h₀ h₁
  refine (congrArg (fun φ => φ.app _ (SSet.yonedaEquiv (𝟙 _))) this).trans ?_
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  exact (congrArg SSet.yonedaEquiv
    (SSet.yonedaEquiv_symm_naturality_left _ T)).trans (Equiv.apply_symm_apply _ _)

end InfinityCat

namespace FactorizationHomology

universe w

open InfinityCat

variable {n : ℕ}

/-- A rectilinear embedding of unions of cubes, followed by a framed embedding in a manifold, is
an edge of the cubes over the manifold. -/
theorem exists_edge_cubesOver (G : FramedManifold n) {k l : ℕ}
    {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l)} (hε : ε.IsRect)
    (g : Emb1 (Sum.inl l : Piece n) (Sum.inr G)) :
    ∃ e : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) _⦋1⦌,
      ((CubeUnions n).fromPreimage _ ≫ (CubeUnions n).ι).app _ e =
        (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) := by
  let S : (nerve (FrFam.{w} n)) _⦋2⦌ :=
    ComposableArrows.mk₂ (FrFam.singleHom.{w} ε) (FrFam.singleHom.{w} g)
  have hS : (FrOp.ofNerve n).app _ S ∈ (underlying (FrOp.proj.{w} n)).obj (op ⦋2⦌) := by
    refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const ⦋2⦌ ⦋0⦌ 0, ?_⟩
    refine Eq.trans ?_ (congrArg (fun φ : nerve (FrFam.{w} n) ⟶ NFin.{w} => φ.app _ S)
      (FrOp.ofNerve_comp_proj n)).symm
    exact ComposableArrows.ext₂ rfl rfl rfl (funext fun i : Fin 1 => by fin_cases i; rfl)
      (funext fun i : Fin 1 => by fin_cases i; rfl)
  obtain ⟨e, he⟩ := altSliceOver.exists_edge_of_triangle
    (x := IsChiralHomology.pieceVertex (Sum.inr G)) (⟨_, hS⟩ : (underlying _ : SSet.{w}) _⦋2⦌)
    (by
      apply Subtype.ext
      change (FrOp.{w} n).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op
        ((FrOp.ofNerve.{w} n).app (op ⦋2⦌) S) = _
      refine Eq.trans (NatTrans.naturality_apply (FrOp.ofNerve.{w} n)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op S).symm ?_
      exact congrArg ((FrOp.ofNerve.{w} n).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hf : (FrOp.{w} n).δ 2 ((FrOp.ofNerve n).app _ S) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) := by
    rw [← SSet.δ_naturality_apply]
    exact congrArg _ (nerve.δ₂_mk₂_eq _ _)
  have he' : (altSliceOver.forget _ ≫ (underlying (FrOp.proj.{w} n)).ι).app _ e =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) :=
    (congrArg Subtype.val he).trans hf
  refine ⟨⟨e, ?_⟩, he'⟩
  change (altSliceOver.forget _ ≫ (underlying (FrOp.proj.{w} n)).ι).app _ e ∈
    (CubeUnions.{w} n).obj (op ⦋1⦌)
  rw [he']
  exact ⟨(FrOp.ofNerve_app_mk₁_mem_underlying_iff _).2 ⟨ε, rfl⟩,
    edge_mem_cubeFamilies _ (fun _ => ⟨k, rfl⟩) (fun _ => ⟨l, rfl⟩) fun _ => hε⟩

end FactorizationHomology
