/-
The algebra directions of composite algebras in the pointed objects of compatible rows.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Degeneracy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.CompatibleDirections
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedSquares

/-!
# The algebra directions of the pointed objects of compatible rows

If compatible rows present a complete `S`, the degeneracies of the rows of pointed objects are
homotopy monomorphisms.  So the composite algebras in the pointed rows of a compatible presentation
are Segal in every direction of the algebras.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_coreMap_ihom_underlying_pointed`
* `HigherCat.Bridge.isSegalSpace_slice_of_pointedRows`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

variable {n m : ℕ} {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {U : 𝒱' ⟶ 𝒱} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}

/-- The degeneracy from the infinity-category underlying the pointed row at `(0, …, 0)` of a
presentation of a complete `S` is a homotopy monomorphism on cores of maps out of every
simplex. -/
theorem isHomotopyPullback_diag_coreMap_ihom_underlying_pointed
    (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))
    (hS : IsSymmetricMonoidalComplete S) (h : IsRowPresentation π S)
    (l : Fin m → SimplexCategory)
    {G : (underlying (π'.app (op (zeroIndex m))) : SSet.{u}) ⟶
      (underlying (π'.app (op l)) : SSet.{u})}
    (hG : G ≫ (underlying (π'.app (op l))).ι =
      (underlying (π'.app (op (zeroIndex m)))).ι ≫ 𝒱'.map (toZero l).op) (j : ℕ) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G))
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map G)) := by
  have := fun l => quasicategory_imageFibre (fun l => (hU l).1) (π := π') 1 l
  have hq : ∀ l, Quasicategory (underlying (π'.app (op l)) : SSet.{u}) := fun l =>
    have := (hU (op l)).1.1.1
    quasicategory_fibre _ _
  let r : ∀ l, (imageFibre π' 1 l : SSet.{u}) ⟶ (underlying (π'.app (op l)) : SSet.{u}) :=
    fun l => fibreOverMap ((imageRowIncl 𝒱').app (op l)) rfl (NFin.pt 1)
  have hmono : ∀ l, Mono (r l) := fun l =>
    mono_of_mono_fac (h := imageFibreIncl π' 1 l) (fibreOverMap_ι _ _ _)
  have hfull : ∀ l, IsFullImage (r l) := fun l d σ hσ => by
    refine ⟨⟨⟨σ.1, fun v => ?_⟩, σ.2⟩, rfl⟩
    obtain ⟨a, ha⟩ := hσ (v.toOrderHom 0)
    rw [SimplexCategory.eq_const_of_zero v]
    exact (congrArg (fun x : (underlying (π'.app (op l)) : SSet.{u}) _⦋0⦌ =>
      x.1 ∈ imageObjects 𝒱' (op l)) ha).mp ((vertex_mem_fullSubcomplex_iff _).1 a.1.2)
  have : IsIso (r (zeroIndex m)) := by
    have : ∀ d, IsIso ((r (zeroIndex m)).app d) := fun d => by
      refine (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun σ => hfull _ σ fun v => ?_⟩
      · exact (mono_iff_injective _).1 inferInstance e
      · let x : (underlying (π'.app (op (zeroIndex m))) : SSet.{u}) _⦋0⦌ :=
          (underlying (π'.app (op (zeroIndex m))) : SSet.{u}).map
            (SimplexCategory.const ⦋0⦌ d.unop v).op σ
        refine ⟨⟨⟨x.1, (vertex_mem_fullSubcomplex_iff _).2 ⟨x.1, ?_⟩⟩, x.2⟩, rfl⟩
        rw [show toZero (zeroIndex m) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
          CategoryTheory.Functor.map_id]
        rfl
    exact NatIso.isIso_of_isIso_app _
  have hsq : imageFibreMap π' 1 (toZero l) ≫ r l = r (zeroIndex m) ≫ G := by
    refine (cancel_mono (underlying (π'.app (op l))).ι).1 ?_
    have hr : ∀ l, r l ≫ (underlying (π'.app (op l))).ι = imageFibreIncl π' 1 l := fun l =>
      fibreOverMap_ι _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hr l)).trans ?_)
    refine Eq.trans ?_ ((congrArg (r _ ≫ ·) hG).symm.trans (Category.assoc _ _ _).symm)
    rw [imageFibreMap_incl, ← Category.assoc (r _), hr]
  have h₁ : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' 1 (toZero l))))
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' 1 (toZero l)))) := by
    have key := (isHomotopyPullback_coreMap_iff_sset rfl).1
      (isHomotopyPullback_coreMap_imageFibre_degeneracy_pointed hU hS h (NFin.pt 1) j l)
    rwa [CategoryTheory.Functor.map_id, SSet.coreMap_id] at key
  refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence
    (α := SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (r (zeroIndex m)))) (γ := 𝟙 _)
    ?_ (isWeakEquivalence_id _) ?_).1 (isHomotopyPullback_diag_comp h₁
      (isHomotopyPullback_diag_core_of_full (r l) (hfull l) _))
  · exact (isWeakEquivalence_iff _).1 (SSet.isWeakEquivalence_coreMap
      (SSet.isCategoricalEquivalence_of_rlp (MorphismProperty.of_isIso _ _)))
  · rw [Category.comp_id, ← SSet.coreMap_comp, ← SSet.coreMap_comp,
      ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hsq]

/-- The composite algebras in the rows of pointed objects of a compatible presentation of a
complete `S` are Segal in the directions of the algebras. -/
theorem isSegalSpace_slice_of_pointedRows (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))
    (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π')
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π' n Y)
    (k : SegalGamma) (i : Fin n) (K : Fin (n + 1 + m) → SimplexCategory) :
    IsSegalSpace ((Y.obj k).slice (Fin.castAdd m i.castSucc) K) := by
  obtain ⟨hπ, Y₀, -, -, -, hY₀, -⟩ := id h
  refine isSegalSpace_slice_of_isCompatibleRows (fun l => (hU l).1) (fun l e he => ?_) hc
    (fun l G hG j => isHomotopyPullback_diag_coreMap_ihom_underlying_pointed hU hS h l hG j)
    hY k i K
  exact (hU _).isCoCartesianEdge_map (hU _) (U.naturality _)
    (isCoCartesianEdge_map_toZero hπ hY₀ l) he

end HigherCat.Bridge
