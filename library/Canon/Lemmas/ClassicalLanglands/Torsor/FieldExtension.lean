import Canon.ClassicalLanglands.BunSemistable.ExtensionMap
import Canon.Lemmas.ClassicalLanglands.Torsor.BaseChangeInverse
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors

/-!
# Inverse images of torsors over a larger field

Let `K` be a field over `k`. A torsor under `G = Spec H` on a scheme over `k` has an inverse image
on every scheme over `K` that maps to it: a torsor under `Spec (K ⊗ H)` with an equivariant map to
the given one. It is the fibre product, and so it is unique up to a unique isomorphism.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.extensionIso`: the group of `K ⊗ H` as a change of base.
* `AlgebraicGeometry.SchemeTorsor.restrictField`: a torsor over `K` as a torsor over `k`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_isInverseImage`
* `AlgebraicGeometry.SchemeTorsor.isPullback_extension`
* `AlgebraicGeometry.SchemeTorsor.existsUnique_mapOver_extension`
* `AlgebraicGeometry.SchemeTorsor.IsInverseImage.nonempty_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct
open scoped MonObj CategoryTheory.Obj

namespace AlgebraicGeometry.SchemeTorsor

section Group

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (K : Type u) [Field K]
  [Algebra k K]

/-- The change of base of the group `Spec H` to the field `K` is the group `Spec (K ⊗ H)`. -/
def extensionIso :
    (Over.pullback (Spec (.of K) ↘ Spec (.of k))).obj
        ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≅
      (Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K)) :=
  Over.isoMk (pullbackSymmetry .. ≪≫ pullbackSpecIso' k K H)
    (comp_over (pullbackSymmetry .. ≪≫ pullbackSpecIso' k K H).hom (Spec (.of K)))

/-- The isomorphism from the change of base is one of groups. -/
instance isMonHom_extensionIso_hom : IsMonHom (extensionIso k H K).hom :=
  inferInstanceAs (IsMonHom ((pullbackSymmetry .. ≪≫ pullbackSpecIso' k K H).hom.asOver
    (Spec (.of K))))

/-- The projection from `Spec (K ⊗ H)` to `Spec H` is that of the change of base. -/
theorem extensionIso_inv_fst : (extensionIso k H K).inv.left ≫ pullback.fst _ _ =
    (extensionProj k H K).left := by
  change (pullbackSymmetry .. ≪≫ pullbackSpecIso' k K H).inv ≫ pullback.fst _ _ = _
  rw [Iso.trans_inv, Category.assoc, pullbackSymmetry_inv_comp_fst]
  exact pullbackSpecIso_inv_snd ..

/-- The point of `Spec H` that a point of `Spec (K ⊗ H)` gives. -/
theorem pointOfBaseChange_comp_extensionIso_inv {T : Over (Spec (CommRingCat.of K))}
    (g : T ⟶ (Spec (CommRingCat.of (K ⊗[k] H))).asOver (Spec (CommRingCat.of K))) :
    pointOfBaseChange _ (g ≫ (extensionIso k H K).inv) =
      (Over.map _).map g ≫ extensionProj k H K := by
  refine Over.OverMorphism.ext ?_
  rw [pointOfBaseChange_left, Over.comp_left, Category.assoc, extensionIso_inv_fst]
  rfl

end Group

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K] {Y' Y'' : Over (Spec (CommRingCat.of K))} {Y Z : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y'}
  {P' : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y''}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {R : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Z} {f : Y'.left ⟶ Y.left}

/-- **Inverse images of torsors over a larger field exist.** -/
theorem exists_isInverseImage (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y)
    (hf : f ≫ Y.hom = Y'.hom ≫ (Spec (.of K) ↘ Spec (.of k))) :
    ∃ P : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y',
      P.IsInverseImage Q f := by
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec (.of K) ↘ Spec (.of k)
  let f' : (Over.map b).obj Y' ⟶ Y := Over.homMk f hf
  let P₀ := changeBase b (Q.pullback f')
  refine ⟨LanglandsTheory.BunPicard.ofGroupIso P₀ (extensionIso k H K).inv,
    (changeBaseTotal b (Q.pullback f')).hom ≫ Q.pullbackFst f', ?_, ?_⟩
  · have h := changeBaseTotal_hom_proj_assoc b (Q.pullback f') f'
    rw [← Q.pullbackFst_proj f'] at h
    exact congrArg CommaMorphism.left ((Category.assoc _ _ _).trans h)
  · have h := map_lift_changeBaseAct b (Q.pullback f') (fst P₀.tot _)
      (snd P₀.tot _ ≫ (extensionIso k H K).inv)
    rw [pointOfBaseChange_comp_extensionIso_inv] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.pullbackFst f') h).trans ?_)
    rw [Category.assoc, act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]
    rfl

/-- A torsor under the group `Spec (K ⊗ H)` over `K` as one under `Spec H` over `k`. -/
def restrictField (P : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y') :
    SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      ((Over.map (Spec (.of K) ↘ Spec (.of k))).obj Y') :=
  descendBase _ (LanglandsTheory.BunPicard.ofGroupIso P (extensionIso k H K).hom)

/-- The map of bases of an inverse image lies over the smaller field. -/
theorem IsInverseImage.comp_hom (h : P.IsInverseImage Q f) :
    f ≫ Y.hom = Y'.hom ≫ (Spec (.of K) ↘ Spec (.of k)) := by
  obtain ⟨q, hq, -⟩ := h
  have := P.flat
  have := P.surjective
  have := Flat.epi_of_flat_of_surjective P.proj.left
  rw [← cancel_epi P.proj.left, ← reassoc_of% hq, Over.w Q.proj, Over.w q, Over.w_assoc P.proj]
  rfl

variable {q : (Over.map (Spec (.of K) ↘ Spec (.of k))).obj P.tot ⟶ Q.tot}
  (hq : q.left ≫ Q.proj.left = P.proj.left ≫ f)
  (ha : (Over.map _).map P.act ≫ q = lift ((Over.map _).map (fst _ _) ≫ q)
    ((Over.map _).map (snd _ _) ≫ extensionProj k H K) ≫ Q.act)

include ha in
/-- An equivariant map, read over the smaller field, is equivariant. -/
theorem restrictField_act_comp :
    P.restrictField.act ≫ q =
      lift (fst P.restrictField.tot _ ≫ q) (snd P.restrictField.tot _) ≫ Q.act := by
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec (.of K) ↘ Spec (.of k)
  let κ := prodComparisonBase b (G := (Spec (.of H)).asOver (Spec (.of k))) P.tot
  have h₁ : κ ≫ P.restrictField.act =
      (Over.map b).map (lift (fst P.tot _) (snd P.tot _ ≫ (extensionIso k H K).hom) ≫ P.act) :=
    IsIso.hom_inv_id_assoc _ _
  have h₂ : κ ≫ fst P.restrictField.tot _ = (Over.map b).map (fst _ _) := lift_fst _ _
  have h₃ : κ ≫ snd P.restrictField.tot _ =
      (Over.map b).map (snd P.tot _ ≫ (extensionIso k H K).hom) ≫ extensionProj k H K := by
    refine (lift_snd _ _).trans ?_
    rw [← pointOfBaseChange_comp_extensionIso_inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₄ := (Over.map b).map (lift (fst P.tot _) (snd P.tot _ ≫ (extensionIso k H K).hom)) ≫= ha
  rw [comp_lift_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    lift_fst, lift_snd, ← h₃, ← h₁, ← h₂] at h₄
  exact (cancel_epi κ).1 ((Category.assoc _ _ _).symm.trans (h₄.trans ((congrArg
    (CartesianMonoidalCategory.lift · _ ≫ Q.act) (Category.assoc _ _ _)).trans
      (comp_lift_assoc _ _ _ _).symm)))

include hq ha

/-- **An equivariant map exhibits an inverse image**: its square is cartesian. -/
theorem isPullback_extension : IsPullback q.left P.proj.left Q.proj.left f :=
  (isPullback_of_equivariant (Q := P.restrictField)
    (f := Over.homMk f (IsInverseImage.comp_hom ⟨q, hq, ha⟩)) q
    (Over.OverMorphism.ext hq) (restrictField_act_comp ha)).map (Over.forget _)

/-- Maps into an inverse image are determined by their composites with the two projections. -/
theorem hom_ext_extension {T : Over (Spec (CommRingCat.of K))} {x y : T ⟶ P.tot}
    (h₁ : (Over.map _).map x ≫ q = (Over.map _).map y ≫ q) (h₂ : x ≫ P.proj = y ≫ P.proj) :
    x = y :=
  Over.OverMorphism.ext ((isPullback_extension hq ha).hom_ext (congrArg CommaMorphism.left h₁)
    (congrArg CommaMorphism.left h₂))

/-- **Maps of torsors to an inverse image** are the equivariant maps to the given torsor. -/
theorem existsUnique_mapOver_extension {f' : Y''.left ⟶ Y.left}
    {q' : (Over.map (Spec (.of K) ↘ Spec (.of k))).obj P'.tot ⟶ Q.tot}
    (hq' : q'.left ≫ Q.proj.left = P'.proj.left ≫ f')
    (ha' : (Over.map _).map P'.act ≫ q' = lift ((Over.map _).map (fst _ _) ≫ q')
      ((Over.map _).map (snd _ _) ≫ extensionProj k H K) ≫ Q.act)
    (g : Y'' ⟶ Y') (w : g.left ≫ f = f') :
    ∃! n : MapOver g P' P, (Over.map _).map n.hom ≫ q = q' := by
  have hP := isPullback_extension hq ha
  let φ : P'.tot ⟶ P.tot := Over.homMk (hP.lift q'.left (P'.proj ≫ g).left
    (by rw [hq', Over.comp_left, Category.assoc, w])) (by
      rw [← Over.w P.proj, IsPullback.lift_snd_assoc]
      exact Over.w (P'.proj ≫ g))
  have h₁ : (Over.map _).map φ ≫ q = q' := Over.OverMorphism.ext (hP.lift_fst _ _ _)
  have h₂ : φ ≫ P.proj = P'.proj ≫ g := Over.OverMorphism.ext (hP.lift_snd _ _ _)
  have h₃ : P'.act ≫ φ = CartesianMonoidalCategory.lift (fst _ _ ≫ φ) (snd _ _) ≫ P.act := by
    refine hom_ext_extension hq ha ?_ ?_
    · rw [Functor.map_comp, Category.assoc, h₁, ha', Functor.map_comp, Category.assoc,
        ha, comp_lift_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, lift_fst,
        lift_snd, Functor.map_comp, Category.assoc, h₁]
    · rw [Category.assoc, h₂, reassoc_of% P'.act_proj, Category.assoc, P.act_proj, lift_fst_assoc,
        Category.assoc, h₂]
  refine ⟨⟨φ, isPullback_of_equivariant φ h₂ h₃, h₃⟩, h₁,
    fun n hn => MapOver.ext (hom_ext_extension hq ha ?_ ?_)⟩
  · exact hn.trans h₁.symm
  · exact n.isPullback.w.trans h₂.symm

omit hq ha

/-- **Inverse images of torsors over a larger field are unique up to isomorphism.** -/
theorem IsInverseImage.nonempty_iso
    {P' : SchemeTorsor ((Spec (.of (K ⊗[k] H))).asOver (Spec (.of K))) Y'}
    (h : P.IsInverseImage Q f) (h' : P'.IsInverseImage Q f) : Nonempty (P' ≅ P) :=
  let ⟨_, hq, ha⟩ := h
  let ⟨_, hq', ha'⟩ := h'
  let ⟨n, _⟩ := (existsUnique_mapOver_extension hq ha hq' ha' (𝟙 Y') (Category.id_comp f)).exists
  ⟨n.toIso rfl⟩

/-- An inverse image of an inverse image of torsors over the smaller field is one. -/
theorem IsInverseImage.comp (h : P.IsInverseImage Q f) {g : Y ⟶ Z} (n : MapOver g Q R) :
    P.IsInverseImage R (f ≫ g.left) := by
  obtain ⟨q, hq, ha⟩ := h
  refine ⟨q ≫ n.hom, ?_, ?_⟩
  · rw [← Over.comp_left, Category.assoc, n.isPullback.w, Over.comp_left, Over.comp_left,
      reassoc_of% hq]
  · rw [reassoc_of% ha, n.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

end AlgebraicGeometry.SchemeTorsor

end
