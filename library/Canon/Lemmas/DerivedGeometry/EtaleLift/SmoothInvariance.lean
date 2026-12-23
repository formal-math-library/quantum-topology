import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance

/-!
# Smooth maps of animated algebras compose

Smooth maps compose along `2`-simplices, invertible maps are smooth, and being smooth is
invariant under invertible maps in the homotopy category.

## Main results

* `DerivedGeometry.animatedAlgebras.IsSmooth.comp`: composition.
* `DerivedGeometry.animatedAlgebras.isSmooth_of_isInvertibleEdge`.
* `DerivedGeometry.animatedAlgebras.IsSmooth.of_homMk_eq`: invariance.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- An étale map is smooth. -/
theorem IsEtale.isSmooth {e : (animatedAlgebras k) _⦋1⦌} (he : IsEtale e) : IsSmooth e :=
  ⟨he.1, ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 he.2).2⟩

/-- An edge of a simplex is smooth exactly when the simplex is so between its two vertices. -/
theorem isSmooth_map_iff {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
    (θ : m ⟶ op ⦋1⦌) {i j : Fin (m.unop.len + 1)}
    (hi : θ.unop.toOrderHom (0 : Fin 2) = i) (hj : θ.unop.toOrderHom (1 : Fin 2) = j)
    (h : i ≤ j) : IsSmooth ((animatedAlgebras k).map θ σ) ↔
      (((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Flat ∧
        ∀ n, (homotopyGroupMap n σ h).IsSemilinearBaseChange) ∧
        ((piZeroChain σ).map (homOfLE h)).hom.toRingHom.Smooth :=
  and_congr (isFlat_map_iff σ θ hi hj h)
    (piZeroMap_map_iff θ σ RingHom.Smooth.respectsIso _ hi hj h)

variable {x y z : (animatedAlgebras k) _⦋0⦌} {e₀₁ : SSet.Edge x y} {e₁₂ : SSet.Edge y z}
  {e₀₂ : SSet.Edge x z}

/-- **Smooth maps compose.** -/
theorem IsSmooth.comp (s : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀₁ : IsSmooth e₀₁.edge)
    (h₁₂ : IsSmooth e₁₂.edge) : IsSmooth e₀₂.edge := by
  rw [← s.d₂] at h₀₁
  rw [← s.d₀] at h₁₂
  rw [← s.d₁]
  have h₁ := (isSmooth_map_iff s.simplex (SimplexCategory.δ 2).op (i := (0 : Fin 3)) (j := 1)
    rfl rfl (Fin.zero_le _)).1 h₀₁
  have h₂ := (isSmooth_map_iff s.simplex (SimplexCategory.δ 0).op (i := (1 : Fin 3)) (j := 2)
    rfl rfl (Fin.le_last _)).1 h₁₂
  refine (isSmooth_map_iff s.simplex (SimplexCategory.δ 1).op (i := (0 : Fin 3)) (j := 2) rfl rfl
    (Fin.zero_le _)).2 ⟨flat_trans s.simplex h₁.1 h₂.1, ?_⟩
  have hcomp := (piZeroChain s.simplex).map_comp (homOfLE (Fin.zero_le (1 : Fin 3)))
    (homOfLE (Fin.le_last (1 : Fin 3)))
  exact (congrArg (fun t => t.hom.toRingHom.Smooth) hcomp).mpr (h₁.2.comp h₂.2)

/-- **An invertible map is smooth.** -/
theorem isSmooth_of_isInvertibleEdge (e : SSet.Edge x y)
    (he : InfinityCat.IsInvertibleEdge e) : IsSmooth e.edge :=
  (isEtale_of_isInvertibleEdge e he).isSmooth

/-- **Being smooth is invariant under invertible maps in the homotopy category.** -/
theorem IsSmooth.of_homMk_eq {x' y' : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge x y}
    {e' : SSet.Edge x' y'} {i : SSet.Edge x' x} {j : SSet.Edge y y'}
    (hi : InfinityCat.IsInvertibleEdge i) (hj : InfinityCat.IsInvertibleEdge j)
    (h : homMk (V := (truncation 2).obj (animatedAlgebras k)) e'.toTruncated =
      homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
        homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated ≫
          homMk (V := (truncation 2).obj (animatedAlgebras k)) j.toTruncated)
    (he : IsSmooth e.edge) : IsSmooth e'.edge := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj (animatedAlgebras k)) i.toTruncated ≫
      homMk (V := (truncation 2).obj (animatedAlgebras k)) e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff i e g).2 hg.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff g j e').2 (by rw [h, hg, Category.assoc])
  exact ((isSmooth_of_isInvertibleEdge i hi).comp s he).comp t (isSmooth_of_isInvertibleEdge j hj)

end DerivedGeometry.animatedAlgebras

end
