import Canon.Lemmas.ComplementaryLemmas.Spectral.TypeInvertible
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Invertible points of the spectrum of a commutative monoid

A commutative monoid `M` is a coalgebra of the opposite of the category of types. Its spectrum is a
functor to commutative groups exactly when `M` is a group.

## Main results

* `ComplementaryLemmas.TypeFamily.isUnit_of_forall_isInvertibleVertex`
* `ComplementaryLemmas.TypeFamily.isInvertibleVertex_of_forall_isUnit`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet Opposite MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas

/-- The edges of a homotopy over the base lie over identities. -/
theorem isVerticalOver_componentEdge {Q X : SSet.{u}}
    {p : X ⟶ Q ⊗ nerve (AsSmall.{u} FinBasedSet.Skel)} (H : X ⊗ Δ[1] ⟶ X) (hH : H ≫ p = fst _ _ ≫ p)
    {q₀ q₁ : X ⟶ X} (h₀ : ι₀ ≫ H = q₀) (h₁ : ι₁ ≫ H = q₁) (v : X _⦋0⦌) {n : FinBasedSet.Skel}
    (hv : (p ≫ snd _ _).app _ v = finPointedVertex n) :
    IsVerticalOver p (InfinityCat.componentEdge H h₀ h₁ v).edge (finPointedEdge (𝟙 n)) := by
  have h : p.app _ (InfinityCat.componentEdge H h₀ h₁ v).edge = p.app _ (X.σ 0 v) :=
    congrArg (fun k : X ⊗ Δ[1] ⟶ _ => k.app _ (X.σ 0 v, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hH
  have h' : (p ≫ fst _ _).app _ (InfinityCat.componentEdge H h₀ h₁ v).edge =
      Q.σ 0 ((p ≫ fst _ _).app _ v) :=
    (congrArg Prod.fst h).trans (σ_naturality_apply (p ≫ fst _ _) 0 v)
  refine ⟨h'.trans (congrArg (Q.σ 0) ?_), ?_⟩
  · refine Eq.symm ((δ_naturality_apply (p ≫ fst _ _) 1 _).trans ((congrArg (Q.δ 1) h').trans ?_))
    exact ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ Q (i := (0 : Fin 1))) _
  · refine (congrArg Prod.snd h).trans ((σ_naturality_apply (p ≫ snd _ _) 0 v).trans ?_)
    rw [hv]
    refine (nerve.σ_zero_nerveEquiv_symm _).trans (congrArg ComposableArrows.mk₁ ?_)
    exact (AsSmall.up.map_id n).symm

namespace TypeFamily

variable (M : Type) [CommMonoid M] (T : TensorOfTuples presentation)

/-- The points of the spectrum of `M` are the maps out of the powers of `M`. -/
theorem exists_mapsOut : ∃ (F : AsSmall.{1} TypeFamily ⥤ Functor.Fiber overFin opOne.{1})
    (_ : Functor.Fiber.fiberInclusion ⋙ F = 𝟭 _)
    (_ : ∀ {n : ℕ} {A : Fin n → Type} {X : Type} (e : (∀ j, A j) ≃ X), IsIso (F.map (toTuple e)))
    (e : nerve (MapsOut (sectionOver M ⋙ F)) ≅ mapsFromTotal ((coalgebra M).sec ≫ T.toMap)),
      e.hom ≫ mapsFrom ((coalgebra M).sec ≫ T.toMap) =
        mapsOutProj (sectionOver M ⋙ F) ≫ (fiberNerveIso overFin).hom ▷ _ := by
  obtain ⟨F, h, hF, hF'⟩ := T.exists_functor
  refine ⟨F, hF, fun e => hF' _ _ (toTuple_over e) (isCartesianEdge_toTuple e), ?_⟩
  have h' : (coalgebra M).sec ≫ T.toMap =
      nerveMap (sectionOver M ⋙ F) ≫ (fiberNerveIso overFin).hom := by
    rw [← h]
    rfl
  rw [h']
  exact exists_iso_mapsOut _ _

variable {M T}

/-- If every point over `⟨1⟩` of a functor equivalent to the spectrum of `M` is invertible, every
element of `M` is. -/
theorem isUnit_of_forall_isInvertibleVertex {X : SSet.{1}}
    {p : X ⟶ fiber presentation (finPointedOpVertex 1) ⊗ nerve (AsSmall.{1} FinBasedSet.Skel)}
    {f : X ⟶ mapsFromTotal ((coalgebra M).sec ≫ T.toMap)}
    (hf : IsFiberHomotopyEquiv p (mapsFrom ((coalgebra M).sec ≫ T.toMap)) f)
    (h : ∀ v : X _⦋0⦌, (p ≫ snd _ _).app _ v = finPointedVertex 1 → IsInvertibleVertex p v)
    (m : M) : IsUnit m := by
  obtain ⟨F, hF, hF', e, he⟩ := exists_mapsOut M T
  obtain ⟨k, hk⟩ := value_surjective hF (B := fib PUnit) fun _ => m
  let x : (nerve (MapsOut (sectionOver M ⋙ F))) _⦋0⦌ := nerveEquiv.symm (MapsOut.mk k)
  have he' : e.inv ≫ mapsOutProj (sectionOver M ⋙ F) = mapsFrom ((coalgebra M).sec ≫ T.toMap) ≫
      (fiberNerveIso overFin).inv ▷ _ := by
    rw [Iso.inv_comp_eq, reassoc_of% he, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  obtain ⟨hf', g, hg, -, K, hK⟩ := hf
  have hx : IsInvertibleVertex (mapsOutProj (sectionOver M ⋙ F)) x := by
    let v := e.hom.app _ x
    have hv : (mapsFrom ((coalgebra M).sec ≫ T.toMap) ≫ snd _ _).app _ v = finPointedVertex 1 :=
      congrArg Prod.snd (congrArg (fun q : nerve _ ⟶ _ => q.app _ x) he)
    have h1 := h (g.app _ v) ((congrArg Prod.snd (congrArg (fun q : mapsFromTotal _ ⟶ _ =>
      q.app _ v) hg)).trans hv)
    have h2 := isInvertibleVertex_map f (𝟙 _) (by rw [id_whiskerRight, Category.comp_id, hf']) h1
    have h3 := isInvertibleVertex_map e.inv (fiberNerveIso overFin).inv he' h2
    have h4 := eq_of_isVerticalOver_id _ (isVerticalOver_map e.inv (fiberNerveIso overFin).inv he'
      (isVerticalOver_componentEdge K.h hK K.h₀ K.h₁ v hv))
    have h5 : e.inv.app _ v = x := congrArg (fun q : nerve _ ⟶ _ => q.app _ x) e.hom_inv_id
    exact (h4.trans h5) ▸ h3
  have h' := (exists_partner_iff hF hF' k).1 ((isInvertibleVertex_iff _).1 hx)
  exact (congrFun hk fun _ => PUnit.unit) ▸ h' _

/-- If every element of `M` is invertible, every point over `⟨1⟩` of the spectrum of `M` is. -/
theorem isInvertibleVertex_of_forall_isUnit (h : ∀ m : M, IsUnit m)
    {v : (mapsFromTotal ((coalgebra M).sec ≫ T.toMap)) _⦋0⦌}
    (hv : (mapsFrom ((coalgebra M).sec ≫ T.toMap) ≫ snd _ _).app _ v = finPointedVertex 1) :
    IsInvertibleVertex (mapsFrom ((coalgebra M).sec ≫ T.toMap)) v := by
  obtain ⟨F, hF, hF', e, he⟩ := exists_mapsOut M T
  obtain ⟨x, rfl⟩ : ∃ x, e.hom.app _ x = v :=
    ⟨e.inv.app _ v, congrArg (fun q : mapsFromTotal _ ⟶ _ => q.app _ v) e.inv_hom_id⟩
  refine isInvertibleVertex_map e.hom (fiberNerveIso overFin).hom he ?_
  have hx : (mapsOutProj (sectionOver M ⋙ F) ≫ snd _ _).app _ x = finPointedVertex 1 :=
    (congrArg Prod.snd (congrArg (fun q : nerve _ ⟶ _ => q.app _ x) he)).symm.trans hv
  obtain ⟨⟨⟨B, n⟩, f⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : n = AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ)) :=
    nerveEquiv.symm.injective hx
  exact (isInvertibleVertex_iff (N := sectionOver M ⋙ F) f).2
    ((exists_partner_iff hF hF' f).2 fun b => h _)

end TypeFamily

end ComplementaryLemmas

end
