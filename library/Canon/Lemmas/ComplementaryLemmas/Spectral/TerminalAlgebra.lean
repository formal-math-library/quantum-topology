import Canon.Lemmas.ComplementaryLemmas.Spectral.InitialAlgebra
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.FurtherNotions.WeaklyAffine.ZeroAlgebra

/-!
# The zero algebra is terminal

In a symmetric monoidal infinity-category with a zero object, whose tensor product preserves
colimits in each variable, the zero object is a commutative algebra, and all algebras map to it in an
essentially unique way (Lurie, *Higher algebra*, Corollary 3.2.2.5).

## Main results

* `ComplementaryLemmas.isStronglyFinal_of_isFinalOver`
* `ComplementaryLemmas.exists_isStronglyFinal_algebra`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas

/-- An algebra whose values are final over the pointed finite sets is terminal. -/
theorem isStronglyFinal_of_isFinalOver {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {A : (commutativeAlgebras q : SSet.{u}) _⦋0⦌}
    (hA : ∀ s, IsFinalOver q ((algebraSection q A).app _ s)) : IsStronglyFinal A := by
  intro n σ hσ
  let c : (∂Δ[n + 1] : SSet.{u}) ⟶ _ := σ ≫ (operadAlgebras (𝟙 NFin.{u}) q).ι
  let s : NFin.{u} ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ V := MonoidalClosed.uncurry c
  have hc : c ≫ (ihom NFin.{u}).map q = SSet.const (homVertexEquiv _ _ (𝟙 _)) := by
    have h := congrArg (σ ≫ Subcomplex.homOfLE (inf_le_left : operadAlgebras (𝟙 _) q ≤ _) ≫ ·)
      (fibre_ι_comp ((ihom NFin.{u}).map q) (homVertexEquiv _ _ (𝟙 _)))
    exact h.trans ((congrArg (σ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _))
  have hs : s ≫ q = fst _ _ := (MonoidalClosed.uncurry_natural_right c q).symm.trans
    ((congrArg MonoidalClosed.uncurry (hc.trans (curry_fst _ _).symm)).trans
      (MonoidalClosed.uncurry_curry _))
  have hv : lift (𝟙 NFin.{u}) (SSet.const (boundaryVertex n (Fin.last (n + 1)))) ≫ s =
      algebraSection q A :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry c _).symm.trans
      (congrArg (fun a : (commutativeAlgebras q : SSet.{u}) _⦋0⦌ => algebraSection q a) hσ)
  have hbd : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
      b ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun b => by
    simp [boundary_obj_eq_univ]
  let B : (NFin.{u} ⊗ (Δ[n + 1] : SSet.{u})).Subcomplex := (∂Δ[n + 1]).preimage (snd _ _)
  let f : (B : SSet.{u}) ⟶ V := lift (B.ι ≫ fst _ _) (Subcomplex.lift (B.ι ≫ snd _ _) (by
    rintro d _ ⟨b, rfl⟩
    exact b.2)) ≫ s
  obtain ⟨w, hw, hwq⟩ := IsFinalOver.exists_extension B (fun b => hbd b.2) f (fst _ _)
    (by rw [Category.assoc, hs, lift_fst]) fun m b _ hb => by
      have hk : (⟨_, hbd ((Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2)⟩ :
            (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n (Fin.last (n + 1)) :=
        Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => last_of_notMem_boundary b.2 hb)
      refine (congrArg (IsFinalOver q) ?_).mp (hA (NFin.{u}.map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1))
      rw [← hv]
      exact congrArg (fun y : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ => s.app _ ((_, y) : (NFin.{u} ⊗ _) _⦋0⦌))
        ((InitialVertex.const_app_zero (X := NFin.{u}) _ (NFin.{u}.map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1)).trans hk.symm)
  have hws : NFin.{u} ◁ ∂Δ[n + 1].ι ≫ w = s := by
    ext d a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hw d) ⟨(a.1, a.2.1), a.2.2⟩
  have hwc : ∂Δ[n + 1].ι ≫ MonoidalClosed.curry w = c :=
    (MonoidalClosed.curry_natural_left _ _).symm.trans
      ((congrArg MonoidalClosed.curry hws).trans (MonoidalClosed.curry_uncurry c))
  have hle : Subcomplex.range (MonoidalClosed.curry w) ≤ operadAlgebras (𝟙 NFin.{u}) q := by
    refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_)
    · exact (MonoidalClosed.curry_natural_right _ _).symm.trans
        ((congrArg MonoidalClosed.curry hwq).trans (curry_fst _ _))
    · have ht := ConcreteCategory.congr_hom (NatTrans.congr_app hwc (op ⦋0⦌)) ⟨t, hbd t⟩
      exact (congrArg (· ∈ _) ht).mpr ((vertex_mem_fullSubcomplex_iff _).1 (σ.app _ _).2.2)
  exact ⟨Subcomplex.lift _ hle, (cancel_mono (operadAlgebras (𝟙 NFin.{u}) q).ι).1
    ((Category.assoc _ _ _).trans
      ((congrArg (∂Δ[n + 1].ι ≫ ·) (Subcomplex.lift_ι _ _)).trans hwc))⟩

/-- **The zero algebra is terminal.** -/
theorem exists_isStronglyFinal_algebra {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    {z : (underlying C.proj : SSet.{u}) _⦋0⦌} (hz : IsZeroVertex (underlying C.proj : SSet.{u}) z) :
    ∃ Z : (commutativeAlgebras C.proj : SSet.{u}) _⦋0⦌, IsStronglyFinal Z :=
  let ⟨Z, hZ⟩ := Operators.exists_zeroAlgebra hC hz
  ⟨Z, isStronglyFinal_of_isFinalOver (Operators.isFinalOver_algebraSection hz hZ)⟩

end ComplementaryLemmas
