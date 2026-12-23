import Canon.Lemmas.AlgebraicTopology.KanRealization.Product

/-!
# The realisation of a product

The realisation of a product of two simplicial sets has the product of the realisations as its set
of points. The topologies differ in general, but they have the same continuous maps from compact
Hausdorff spaces.

## Main results

* `ComplementaryLemmas.RealizedOperad.exists_prod_inverse`: the inverse of the two coordinates.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace ComplementaryLemmas.RealizedOperad

variable (K L : SSet.{u})

/-- The point of `|K × L|` given by a point of `|K|` and a point of a simplex of `L`. -/
theorem exists_prod_simplex : ∃ R : ∀ {n : ℕ} (_ : L _⦋n⦌),
    C(SSet.toTop.obj K × stdSimplex ℝ (Fin (n + 1)), SSet.toTop.obj (K ⊗ L)),
    (∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (τ : L _⦋n⦌) x t,
      R (L.map f.op τ) (x, t) = R τ (x, stdSimplex.map f t)) ∧
    ∀ {n : ℕ} (σ : K _⦋n⦌) (τ : L _⦋n⦌) t,
      R τ (simplexMap σ t, t) = simplexMap (X := K ⊗ L) (n := n) (σ, τ) t := by
  choose R hR hR' using exists_prodCoords_inverse K
  refine ⟨fun {n} τ => (SSet.toTop.map (K ◁ yonedaEquiv.symm τ)).hom.comp (R n),
    fun {m n} f τ x t => ?_, fun {n} σ τ t => ?_⟩
  · change SSet.toTop.map (K ◁ yonedaEquiv.symm (L.map f.op τ)) (R m (x, t)) =
      SSet.toTop.map (K ◁ yonedaEquiv.symm τ) (R n (x, stdSimplex.map f t))
    rw [← yonedaEquiv_symm_naturality_left, MonoidalCategory.whiskerLeft_comp, Functor.map_comp,
      ConcreteCategory.comp_apply]
    refine congrArg _ ?_
    obtain ⟨k, z, s, hz⟩ := exists_simplexMap_eq (R m (x, t))
    have h := hR' m (x, t)
    rw [← hz, prodCoords_simplexMap, Prod.mk.injEq] at h
    rw [← hz, toTop_map_simplexMap, ← hR n (simplexMap _ s), prodCoords_simplexMap]
    refine congrArg (R n) (Prod.ext h.1 ?_)
    rw [← h.2]
    have e : (stdSimplex.objEquiv ((K ◁ SSet.stdSimplex.map f).app (op ⦋k⦌) z).2 :
        Fin (k + 1) → Fin (n + 1)) = f ∘ stdSimplex.objEquiv z.2 := rfl
    exact (congrArg (fun e => stdSimplex.map e s) e).trans (stdSimplex.map_comp_apply _ _ s).symm
  · change SSet.toTop.map (K ◁ yonedaEquiv.symm τ) (R n (simplexMap σ t, t)) = _
    let d : (K ⊗ Δ[n] : SSet.{u}) _⦋n⦌ := (σ, yonedaEquiv (𝟙 Δ[n]))
    have hd : prodCoords K n (simplexMap d t) = (simplexMap σ t, t) := by
      refine (prodCoords_simplexMap d t).trans (Prod.ext rfl ?_)
      exact (congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => stdSimplex.map f t)
        (show stdSimplex.objEquiv (yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = 𝟙 ⦋n⦌ by simp)).trans
          (stdSimplex.map_id_apply t)
    rw [← hd, hR, toTop_map_simplexMap]
    refine congrArg (fun r => simplexMap r t) (Prod.ext rfl ?_)
    exact (yonedaEquiv_comp (𝟙 Δ[n]) (yonedaEquiv.symm τ)).symm.trans (by simp)

/-- The inverse of the two coordinates of a point of `|K × L|`. It is continuous on every compact
Hausdorff space. -/
theorem exists_prod_inverse : ∃ ψ : SSet.toTop.obj K × SSet.toTop.obj L → SSet.toTop.obj (K ⊗ L),
    (∀ {n : ℕ} (σ : K _⦋n⦌) (τ : L _⦋n⦌) t,
      ψ (simplexMap σ t, simplexMap τ t) = simplexMap (X := K ⊗ L) (n := n) (σ, τ) t) ∧
    ∀ {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S]
      (g : C(S, SSet.toTop.obj K × SSet.toTop.obj L)), Continuous fun s => ψ (g s) := by
  obtain ⟨R, hR, hR'⟩ := exists_prod_simplex K L
  have hG x := (existsUnique_desc (X := L)
    (fun n τ => (R τ.1).comp ((ContinuousMap.const _ x).prodMk (ContinuousMap.id _)))
    fun n m k τ f e ρ h t => by
      refine (hR f τ.1 x t).symm.trans ?_
      rw [h]
      exact hR e ρ.1 x t).exists
  choose G hG using hG
  have hG' x {n : ℕ} (τ : L _⦋n⦌) t : G x (simplexMap τ t) = R τ (x, t) := by
    obtain ⟨d, e, -, y, hy⟩ := L.exists_nonDegenerate τ
    rw [hy, simplexMap_map, hG, hR]
    rfl
  refine ⟨fun p => G p.1 p.2, fun σ τ t => (hG' _ τ t).trans (hR' σ τ t), fun {S} _ _ _ g => ?_⟩
  have h : Continuous fun q : SSet.toTop.obj L × S => G (g q.2).1 q.1 :=
    continuous_prod_iff_simplexMap.2 fun n τ => by
      simp only [hG']
      exact (R τ.1).continuous.comp ((continuous_fst.comp (g.continuous.comp continuous_snd)).prodMk
        continuous_fst)
  exact h.comp ((continuous_snd.comp g.continuous).prodMk continuous_id)

end ComplementaryLemmas.RealizedOperad
