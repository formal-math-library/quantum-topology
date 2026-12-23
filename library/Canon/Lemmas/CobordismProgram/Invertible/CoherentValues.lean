import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Coherent transformations with values in a subdiagram

Every value of a homotopy coherent natural transformation at a vertex of a chain is obtained
from a value at a chain of length zero by a structure map of the target. So a transformation
takes its values in a subdiagram, closed under the structure maps and full on its vertices, as
soon as its values at the objects do.

## Main statements

* `CobordismProgram.CoherentFamily.app_vertex_mem`: the vertices of the values.
* `CobordismProgram.coherentNat_postcomp_app_injective`: postcomposition with a levelwise
  monomorphism is injective.
* `CobordismProgram.mem_range_coherentNat_postcomp_iff`: the simplices with values in the
  subdiagram.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

universe u

namespace CobordismProgram

variable {D : Type} [SmallCategory D] {F G G' : D ⥤ SSet.{u}}

/-- A property of the vertices of the target that is preserved by its structure maps holds for
all vertices of the maps of a coherent family when it holds for those of the chains of length
zero. -/
theorem CoherentFamily.app_vertex_mem {K : SSet.{u}} {φ : CoherentFamily F G K}
    (hφ : φ.IsCoherent) (P : ∀ d, (G.obj d) _⦋0⦌ → Prop)
    (hP : ∀ {d d' : D} (f : d ⟶ d') (x : (G.obj d) _⦋0⦌),
      P d x → P d' ((G.map f).app _ x))
    (h₀ : ∀ (d : D) (a : (F.obj d) _⦋0⦌) (k : K _⦋0⦌),
      P d ((φ.evalAt d a).app _ k))
    {n : ℕ} (σ : ComposableArrows D n) (z : (F.obj σ.left ⊗ Δ[n] ⊗ K) _⦋0⦌) :
    P σ.right ((φ n σ).app _ z) := by
  obtain ⟨a, t, k⟩ := z
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  have hθ : (SSet.stdSimplex.map θ).app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
      SSet.stdSimplex.objEquiv.symm θ := by
    apply SSet.stdSimplex.objEquiv.injective
    ext i
    fin_cases i
    rfl
  have hmem : ∀ (τ : ComposableArrows D 0) (a' : (F.obj τ.left) _⦋0⦌),
      P τ.right ((φ 0 τ).app _ (a', SSet.stdSimplex.obj₀Equiv.symm 0, k)) := by
    intro τ a'
    obtain ⟨d, rfl⟩ := ComposableArrows.mk₀_surjective τ
    have e : (φ.evalAt d a').app _ k = (φ 0 (ComposableArrows.mk₀ d)).app _
        (a', SSet.stdSimplex.obj₀Equiv.symm 0, k) := by
      refine congrArg ((φ 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌)) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · exact const_app_vertex a' k
      · exact SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
      · rfl
    exact e ▸ h₀ d a' k
  have h := congrArg (fun ψ => ψ.app (op ⦋0⦌)
    ((a, SSet.stdSimplex.obj₀Equiv.symm 0, k) : (F.obj σ.left ⊗ Δ[0] ⊗ K) _⦋0⦌))
    (hφ 0 n θ σ)
  rw [← hθ]
  exact (congrArg (P σ.right) h).mp (hP _ _ (hmem _ _))

variable (β : G' ⟶ G)

/-- Postcomposition with a transformation whose components are monomorphisms is injective on
every set of simplices. -/
theorem coherentNat_postcomp_app_injective (hβ : ∀ d, Mono (β.app d)) (Δ : SimplexCategoryᵒᵖ) :
    Function.Injective ((coherentNat.postcomp F β).app Δ) := by
  intro φ ψ h
  refine Subtype.ext (funext fun n => funext fun σ => ?_)
  have := hβ σ.right
  exact (cancel_mono (β.app σ.right)).1 (congrFun (congrFun (congrArg Subtype.val h) n) σ)

/-- The components of a transformation are full when a simplex is in the image as soon as its
vertices are; the simplices of coherent transformations that factor through such a levelwise
monomorphism are those all of whose values at the objects lie in the image. -/
theorem mem_range_coherentNat_postcomp_iff (hβ : ∀ d, Mono (β.app d))
    (hfull : ∀ (d : D) {q : SimplexCategory} (s : (G.obj d).obj (op q)),
      (∀ v : ⦋0⦌ ⟶ q, (G.obj d).map v.op s ∈ Set.range ((β.app d).app (op ⦋0⦌))) →
        s ∈ Set.range ((β.app d).app (op q)))
    {q : SimplexCategory} (φ : (coherentNat F G).obj (op q)) :
    φ ∈ Set.range ((coherentNat.postcomp F β).app (op q)) ↔
      ∀ (v : ⦋0⦌ ⟶ q) (d : D) (a : (F.obj d) _⦋0⦌),
        (coherentNat.evalAt d a).app _ ((coherentNat F G).map v.op φ) ∈
          Set.range ((β.app d).app (op ⦋0⦌)) := by
  constructor
  · rintro ⟨ψ, rfl⟩ v d a
    refine ⟨(coherentNat.evalAt d a).app _ ((coherentNat F G').map v.op ψ), ?_⟩
    have h₁ := congrArg (fun t : coherentNat F G' ⟶ G.obj d =>
        t.app (op ⦋0⦌) ((coherentNat F G').map v.op ψ))
      (coherentNat.postcomp_evalAt β d a)
    exact h₁.symm.trans (congrArg ((coherentNat.evalAt d a).app _)
      (NatTrans.naturality_apply (coherentNat.postcomp F β) v.op ψ))
  · intro h
    have hvert : ∀ (d : D) (a : (F.obj d) _⦋0⦌) (k : (SSet.stdSimplex.obj q : SSet.{u}) _⦋0⦌),
        (φ.1.evalAt d a).app _ k ∈ Set.range ((β.app d).app (op ⦋0⦌)) := by
      intro d a k
      obtain ⟨v, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective k
      have e : (coherentNat.evalAt d a).app _ ((coherentNat F G).map v.op φ) =
          (φ.1.evalAt d a).app _ (SSet.stdSimplex.objEquiv.symm v) := by
        have h₂ := congrArg SSet.yonedaEquiv (φ.1.evalAt_comap d a (SSet.stdSimplex.map v))
        rw [SSet.yonedaEquiv_comp] at h₂
        refine h₂.trans (congrArg ((φ.1.evalAt d a).app (op ⦋0⦌)) ?_)
        exact SSet.yonedaEquiv_map v
      exact e ▸ h v d a
    have hall : ∀ (n : ℕ) (σ : ComposableArrows D n),
        SSet.Subcomplex.range (φ.1 n σ) ≤ SSet.Subcomplex.range (β.app σ.right) := by
      rintro n σ ⟨r⟩ _ ⟨z, rfl⟩
      refine hfull _ _ fun v => ?_
      rw [← NatTrans.naturality_apply (φ.1 n σ) v.op z]
      refine CoherentFamily.app_vertex_mem φ.2
        (fun d x => x ∈ Set.range ((β.app d).app (op ⦋0⦌))) ?_ hvert σ _
      rintro d d' f _ ⟨y, rfl⟩
      exact ⟨(G'.map f).app _ y,
        congrArg (fun t => t.app (op ⦋0⦌) y) (β.naturality f)⟩
    have := hβ
    let ψ : CoherentFamily F G' (SSet.stdSimplex.obj q) := fun n σ =>
      SSet.Subcomplex.lift (φ.1 n σ) (hall n σ) ≫ inv (SSet.Subcomplex.toRange (β.app σ.right))
    have hψ : ∀ (n : ℕ) (σ : ComposableArrows D n), ψ n σ ≫ β.app σ.right = φ.1 n σ := by
      intro n σ
      have hb : inv (SSet.Subcomplex.toRange (β.app σ.right)) ≫ β.app σ.right =
          (SSet.Subcomplex.range (β.app σ.right)).ι := by
        rw [IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι]
      simp only [ψ, Category.assoc, hb, SSet.Subcomplex.lift_ι]
    refine ⟨⟨ψ, fun k n θ σ => ?_⟩, Subtype.ext (funext fun n => funext (hψ n))⟩
    refine (cancel_mono (β.app σ.right)).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (ψ k _ ≫ ·) (β.naturality _)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (hψ k _))))))).trans ((φ.2 k n θ σ).trans ?_)
    exact (congrArg (_ ≫ ·) (hψ n σ).symm).trans (Category.assoc _ _ _).symm

end CobordismProgram
