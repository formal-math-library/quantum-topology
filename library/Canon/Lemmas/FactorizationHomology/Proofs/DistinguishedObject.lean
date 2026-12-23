/-
The distinguished object of a surface is the image of the ground field.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Beta.PowerTensor
import Canon.Bridge.Proofs.FactorizationHomology.Products.SymMon
import Canon.Lemmas.FactorizationHomology.EmptyImage
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The distinguished object as the image of the ground field

Let `𝔽` be a factorization homology of surfaces with values in the locally presentable linear
categories over a field `k`.  Its value on an empty surface is the category of vector spaces, and
the distinguished object of a surface `S` is the image of `k` under the functor that `𝔽` gives on
the embedding of an empty surface in `S`.

## Main results

* `FactorizationHomology.exists_isEquivalence_moduleCat`: a unit of the locally presentable linear
  categories is the category of modules, with the ring as its unit object.
* `FactorizationHomology.exists_isDistinguishedObject_iso_iff`: an object is isomorphic to the
  distinguished object of `S` exactly if it is the image of `k` under such a functor.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat PrTensor

namespace FactorizationHomology

open Bridge

/-- An object of a locally presentable linear category whose edge from the empty family is
coCartesian is the image of the ring under an equivalence with the category of modules. -/
theorem exists_isEquivalence_moduleCat {k : Type w} [CommRing k] {V : Pr.{w, w, w+1} k}
    {u : V.carrier}
    (hu : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge (PrOp.Fam.Hom.ofObj u))) :
    ∃ Φ : ModuleCat.{w} k ⥤ V.carrier, Canon.IsCocontinuousLinear k Φ ∧ Φ.IsEquivalence ∧
      Nonempty (Φ.obj (ModuleCat.of k k) ≅ u) := by
  have := isLocallyPresentable_moduleCat.{w} k
  obtain ⟨Φ, hΦ, hΦ', ⟨e⟩⟩ :=
    (isUniversal_const_moduleCat (Fin 0) (PrOp.Fam.empty k).2).exists_equivalence
      ((isUniversalHom_of_isCoCartesianEdge _ hu).isUniversal_multi fun i => i.elim0)
  exact ⟨Φ, hΦ, hΦ', ⟨e.app fun i => i.elim0⟩⟩

/-- An equivalence carries simple objects to simple objects. -/
theorem simple_obj_of_isEquivalence {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (Φ : C ⥤ D) [Φ.IsEquivalence] (X : C) [Simple X] : Simple (Φ.obj X) where
  mono_isIso_iff_nonzero {Y} f _ := by
    refine ⟨fun _ h => id_nonzero X (Φ.map_injective ?_), fun h => ?_⟩
    · rw [Φ.map_id, Φ.map_zero, ← IsIso.inv_hom_id f]
      exact (congrArg (inv f ≫ ·) h).trans comp_zero
    · obtain ⟨Z, ⟨e⟩⟩ : ∃ Z, Nonempty (Φ.obj Z ≅ Y) := ⟨_, ⟨Φ.objObjPreimageIso Y⟩⟩
      obtain ⟨g, hg⟩ := Φ.map_surjective (e.hom ≫ f)
      have : Mono (Φ.map g) := hg ▸ inferInstance
      have : Mono g := Φ.mono_of_mono_map this
      have : IsIso g := isIso_of_mono_of_nonzero fun h' => h <| by
        rw [← cancel_epi e.hom, ← hg, h', Φ.map_zero, comp_zero]
      have : IsIso (e.hom ≫ f) := hg ▸ inferInstance
      exact IsIso.of_isIso_comp_left e.hom f

/-- Two equivalences from the vector spaces to a category carry the field to isomorphic objects. -/
theorem nonempty_iso_obj_field {k : Type w} [Field k] {V : Type*} [Category V]
    (Φ Ψ : ModuleCat.{w} k ⥤ V) [Φ.IsEquivalence] [Ψ.IsEquivalence] :
    Nonempty (Φ.obj (ModuleCat.of k k) ≅ Ψ.obj (ModuleCat.of k k)) := by
  let X := Ψ.inv.obj (Φ.obj (ModuleCat.of k k))
  have hX : Simple X := simple_obj_of_isEquivalence (Φ ⋙ Ψ.inv) (ModuleCat.of k k)
  have := IsSimpleModule.nontrivial k X
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have : IsIso (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)) := isIso_of_hom_simple fun h =>
    hx (by simpa using congrArg (fun f : ModuleCat.of k k ⟶ X => f (1 : k)) h)
  exact ⟨(Ψ.asEquivalence.counitIso.app _).symm ≪≫
    Ψ.mapIso (asIso (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x))).symm⟩

/-- **The distinguished object is the image of the ground field.**  Let `𝔽` be a factorization
homology over a field `k`.  An object `P` of the value `M` of `𝔽` on a surface `S` is isomorphic to
the distinguished object of `S` exactly if it is the image of `k` under a functor of this form: an
equivalence `Φ` from the vector spaces to the value of `𝔽` on an empty surface `E`, followed by the
functor `G` that `𝔽` gives on an embedding of `E` in `S`. -/
theorem exists_isDistinguishedObject_iso_iff {k : Type w} [Field k] {s : Bool}
    {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k}
    (h𝔽 : IsDiskAlgebra s false (PrOp.proj k) ((Disk2Op.{w+1} s false).ι ≫ 𝔽) ∧
      IsSymMonFunctor (Mfld2Op.{w+1} s).2 (PrOp.proj k) 𝔽 ∧
      IsLeftKanExtendedFromDisk2.{w+1, w} s false (PrOp.proj k) 𝔽)
    {S : Surface.{w+1} s} {M : Pr.{w, w, w+1} k} {P : M.carrier} :
    (∃ O, IsDistinguishedObject 𝔽 S M O ∧ Nonempty (O ≅ P)) ↔
      ∃ (E : Surface.{w+1} s) (_ : IsEmpty E)
        (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
        (V : Pr.{w, w, w+1} k) (Φ : ModuleCat.{w} k ⥤ V.carrier) (G : V.carrier ⥤ M.carrier)
        (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
        (Canon.IsCocontinuousLinear k Φ ∧ Φ.IsEquivalence) ∧
          𝔽.app _ (OperadicNerve.edge g) = PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
          Nonempty (G.obj (Φ.obj (ModuleCat.of k k)) ≅ P) := by
  constructor
  · rintro ⟨O, hO, ⟨i⟩⟩
    obtain ⟨V, u, E, hE, g, G, hG, hu, hg, ⟨e⟩⟩ :=
      exists_functor_obj_iso_of_sendsEmptyTo h𝔽.2.1 hO.2
    obtain ⟨Φ, hΦ, hΦ', ⟨e'⟩⟩ := exists_isEquivalence_moduleCat hu
    exact ⟨E, hE, g, V, Φ, G, hG, ⟨hΦ, hΦ'⟩, hg, ⟨G.mapIso e' ≪≫ e ≪≫ i⟩⟩
  · rintro ⟨E, hE, g, V, Φ, G, hG, ⟨-, _⟩, hg, ⟨i⟩⟩
    obtain ⟨N, O, hO⟩ := exists_sendsEmptyTo h𝔽.2.1.1 S
    obtain ⟨W, u, hu⟩ := exists_sendsEmptyTo h𝔽.2.1.1 E
    have h₁ := δ_one_app_edge 𝔽 g
    have h₀ := δ_zero_app_edge 𝔽 g
    rw [hg, PrOp.δ_one_edge] at h₁
    rw [hg, PrOp.δ_zero_edge] at h₀
    obtain rfl : W = V := PrOp.pt_injective (hu.app_pt.symm.trans
      ((congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _)).trans
        (h₁.symm.trans (PrOp.pt_eq_vertex _).symm)))
    obtain rfl : N = M := PrOp.pt_injective (hO.app_pt.symm.trans
      ((congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _)).trans
        (h₀.symm.trans (PrOp.pt_eq_vertex _).symm)))
    have hu' : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge (PrOp.Fam.Hom.ofObj u)) := by
      have h' := h𝔽.2.1.2 _ (OperadicNerve.isCoCartesianEdge_edge_of_isEmpty hE
        (fun Z => Surface.nonempty_unique_hom_of_isEmpty E Z) (OperadicNerve.Fam.Hom.ofEmpty _))
      rwa [show 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
        (OperadicNerve.Fam.singleObj _ _ E))) = _ from hu] at h'
    obtain ⟨Ψ, -, _, ⟨e⟩⟩ := exists_isEquivalence_moduleCat hu'
    obtain ⟨a⟩ := nonempty_iso_obj_field Ψ Φ
    obtain ⟨b⟩ := nonempty_iso_of_sendsEmptyTo g (PrOp.Fam.Hom.ofFunctor G hG) hg hu hO
    exact ⟨O, ⟨h𝔽, hO⟩, ⟨b.symm ≪≫ eqToIso (congrArg (fun F : W.carrier ⥤ N.carrier => F.obj u)
      (PrOp.Fam.Hom.toFunctor_ofFunctor G hG)) ≪≫ G.mapIso (e.symm ≪≫ a) ≪≫ i⟩⟩

end FactorizationHomology
