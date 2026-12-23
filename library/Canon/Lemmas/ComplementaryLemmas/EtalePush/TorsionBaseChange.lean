import Canon.Lemmas.ComplementaryLemmas.EtalePush.Coefficients
import Canon.Lemmas.ComplementaryLemmas.EtalePush.InverseImage
import Canon.Lemmas.ComplementaryLemmas.EtalePush.TorsionStalk

/-!
# Base change of the cohomology of an elliptic curve

Let `E'` be the base change of `E` along a morphism of schemes. If the torsion of `E` is finite
étale, then the sheaves `Sym^k R¹f_* ℤ/ℓ^m` of `E'` are the inverse images of those of `E`
(`ComplementaryLemmas.symCohomology.isIso_comap`).
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped Obj

noncomputable section

namespace ComplementaryLemmas

variable {X Y : Scheme.{u}} {q : Y ⟶ X} {E : CommGrp (Over X)} {E' : CommGrp (Over Y)}
  (φ : E' ≅ (Over.pullback q).mapCommGrp.obj E) (N : ℕ)

/-- The points of a base change of `E` are points of `E`. -/
def baseChangePointsEquiv (T : Over Y) : (T ⟶ E'.X) ≃* ((Over.map q).obj T ⟶ E.X) :=
  MulEquiv.trans
    { toFun x := x ≫ φ.hom.hom.hom.hom
      invFun x := x ≫ φ.inv.hom.hom.hom
      left_inv x := by
        have h := congrArg (fun f ↦ f.hom.hom.hom) φ.hom_inv_id
        exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h).trans (Category.comp_id x))
      right_inv x := by
        have h := congrArg (fun f ↦ f.hom.hom.hom) φ.inv_hom_id
        exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h).trans (Category.comp_id x))
      map_mul' _ _ := MonObj.mul_comp _ _ _ }
    (pullbackPointsEquiv q E T)

/-- The kernel of multiplication by `N` on a base change is the base change of the kernel. -/
lemma isPullback_torsionScheme_mapOver :
    IsPullback (torsionScheme.mapOver φ.hom N).left (torsionScheme E' N).hom
      (torsionScheme E N).hom q := by
  have h (T : Over Y) (x : T ⟶ torsionScheme E' N) :
      ((Over.map q).map x ≫ torsionScheme.mapOver φ.hom N) ≫ torsionScheme.ι E N =
        baseChangePointsEquiv φ T (x ≫ torsionScheme.ι E' N) :=
    torsionScheme.map_mapOver_ι φ.hom N x
  have key (s : PullbackCone (torsionScheme E N).hom q) : ∃! m : s.pt ⟶ (torsionScheme E' N).left,
      m ≫ (torsionScheme.mapOver φ.hom N).left = s.fst ∧ m ≫ (torsionScheme E' N).hom = s.snd := by
    let a : (Over.map q).obj (Over.mk s.snd) ⟶ torsionScheme E N := Over.homMk s.fst s.condition
    let x := (baseChangePointsEquiv φ (Over.mk s.snd)).symm (a ≫ torsionScheme.ι E N)
    have hx : x ^ N = 1 := by
      rw [← map_pow, ← MonObj.comp_pow, torsionScheme.ι_pow, MonObj.comp_one, map_one]
    have h1 (m : Over.mk s.snd ⟶ torsionScheme E' N) :
        (Over.map q).map m ≫ torsionScheme.mapOver φ.hom N = a ↔ m = torsionScheme.point x hx := by
      rw [← cancel_mono (torsionScheme.ι E N), h, ← cancel_mono (torsionScheme.ι E' N),
        torsionScheme.point_ι, MulEquiv.eq_symm_apply]
    refine ⟨(torsionScheme.point x hx).left, ⟨congrArg (·.left) ((h1 _).2 rfl),
      Over.w (torsionScheme.point x hx)⟩, fun m hm ↦ ?_⟩
    exact congrArg (·.left) ((h1 (Over.homMk m hm.2)).1 (Over.OverMorphism.ext hm.1))
  choose m hm hm' using key
  exact ⟨⟨Over.w (torsionScheme.mapOver φ.hom N)⟩, ⟨PullbackCone.IsLimit.mk _ m (fun s ↦ (hm s).1)
    (fun s ↦ (hm s).2) fun s l h1 h2 ↦ hm' s l ⟨h1, h2⟩⟩⟩

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ Y)

/-- The points of a base change of `E` that `N` kills over a geometric point. -/
def baseChangeTorsionEquiv :
    torsionPoints E' N (Over.mk y) ≃* torsionPoints E N (Over.mk (y ≫ q)) where
  toFun p := ⟨baseChangePointsEquiv φ (Over.mk y) p.1,
    (map_pow _ _ _).symm.trans ((congrArg _ p.2).trans (map_one _))⟩
  invFun p := ⟨(baseChangePointsEquiv φ (Over.mk y)).symm p.1,
    (map_pow _ _ _).symm.trans ((congrArg _ p.2).trans (map_one _))⟩
  left_inv p := Subtype.ext ((baseChangePointsEquiv φ (Over.mk y)).symm_apply_apply p.1)
  right_inv p := Subtype.ext ((baseChangePointsEquiv φ (Over.mk y)).apply_symm_apply p.1)
  map_mul' p p' := Subtype.ext (map_mul (baseChangePointsEquiv φ (Over.mk y)) p.1 p'.1)

omit [IsAlgClosed Ω] in
/-- The pull-back of characters to a base change, at the points. -/
lemma eval_comap (χ : torsionDual E N (Over.mk (y ≫ q))) (p : torsionPoints E' N (Over.mk y)) :
    TorsionValues.eval (torsionDual.comap φ.hom N (𝟙 (Over.mk (y ≫ q))) χ) (Additive.ofMul p) =
      TorsionValues.eval χ (Additive.ofMul (baseChangeTorsionEquiv φ N y p)) := by
  let x := torsionScheme.point p.1 (TorsionValues.torsionPoints_pow p)
  have h1 : (Over.map q).map x ≫ torsionScheme.mapOver φ.hom N =
      torsionScheme.point _ (TorsionValues.torsionPoints_pow (baseChangeTorsionEquiv φ N y p)) := by
    rw [← cancel_mono (torsionScheme.ι E N), torsionScheme.map_mapOver_ι, torsionScheme.point_ι,
      torsionScheme.point_ι]
    rfl
  have h2 := torsionScheme.map_lift_mapProd φ.hom N (𝟙 (Over.mk (y ≫ q))) x (𝟙 (Over.mk y))
  have h3 : (Over.map q).map (𝟙 (Over.mk y)) ≫ 𝟙 (Over.mk (y ≫ q)) = 𝟙 (Over.mk (y ≫ q)) :=
    Over.OverMorphism.ext (Category.comp_id _)
  rw [h1, h3] at h2
  exact congrArg χ.1 (congrArg (fun k ↦ k.left (IsLocalRing.closedPoint Ω)) h2)

/-- The characters of the torsion over a geometric point do not change under base change. -/
lemma bijective_torsionDual_comap [IsFinite (torsionScheme E N).hom] :
    Function.Bijective (torsionDual.comap φ.hom N (W := Over.mk y) (𝟙 (Over.mk (y ≫ q)))) := by
  have : IsFinite (torsionScheme E' N).hom :=
    MorphismProperty.of_isPullback (isPullback_torsionScheme_mapOver φ N) ‹_›
  refine ⟨(injective_iff_map_eq_zero _).2 fun χ hχ ↦ ?_, fun ψ ↦ ?_⟩
  · refine (TorsionValues.bijective_eval E N (y ≫ q)).1 (AddMonoidHom.ext fun p ↦ ?_)
    obtain ⟨p, rfl⟩ := (baseChangeTorsionEquiv φ N y).surjective p
    exact (eval_comap φ N y χ p).symm.trans (DFunLike.congr_fun (congrArg TorsionValues.eval hχ) _)
  · obtain ⟨χ, hχ⟩ := (TorsionValues.bijective_eval E N (y ≫ q)).2 ((TorsionValues.eval ψ).comp
      (MonoidHom.toAdditive (baseChangeTorsionEquiv φ N y).symm.toMonoidHom))
    refine ⟨χ, (TorsionValues.bijective_eval E' N y).1 (AddMonoidHom.ext fun p ↦ ?_)⟩
    refine (eval_comap φ N y χ p).trans ((DFunLike.congr_fun hχ _).trans ?_)
    exact congrArg (fun p ↦ TorsionValues.eval ψ (Additive.ofMul p))
      ((baseChangeTorsionEquiv φ N y).symm_apply_apply p)

/-- An isomorphism `M ≅ M'` gives an isomorphism `ℤ/N ⊗ Sym^k M ≅ ℤ/N ⊗ Sym^k M'`. -/
lemma bijective_symModMap {M M' : Type u} [AddCommGroup M] [AddCommGroup M'] (k N : ℕ) (f : M →+ M')
    (hf : Function.Bijective f) : Function.Bijective (symModMap k (dvd_refl N) f) := by
  let e := AddEquiv.ofBijective f hf
  have h1 : e.symm.toAddMonoidHom.comp f = AddMonoidHom.id _ :=
    AddMonoidHom.ext e.symm_apply_apply
  have h2 : f.comp e.symm.toAddMonoidHom = AddMonoidHom.id _ :=
    AddMonoidHom.ext e.apply_symm_apply
  refine Function.bijective_iff_has_inverse.2 ⟨symModMap k (dvd_refl N) e.symm.toAddMonoidHom,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← AddMonoidHom.comp_apply, ← symModMap_comp, h1, symModMap_id, AddMonoidHom.id_apply]
  · rw [← AddMonoidHom.comp_apply, ← symModMap_comp, h2, symModMap_id, AddMonoidHom.id_apply]

/-- Let `E_N` be finite étale for `N = ℓ^m`. Then the sheaf `Sym^k R¹f_* ℤ/N` of a base change of
`E` is the inverse image of that of `E`. -/
theorem symCohomology.isIso_comap (ℓ k : ℕ) (m : ℕᵒᵖ) [IsFinite (torsionScheme E (ℓ ^ m.unop)).hom]
    [AlgebraicGeometry.Etale (torsionScheme E (ℓ ^ m.unop)).hom] :
    IsIso (((q.etaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u} _ _).homEquiv _ _).symm
      ((symCohomology.comap φ.hom ℓ k).app m)) := by
  have : IsFinite (torsionScheme E' (ℓ ^ m.unop)).hom :=
    MorphismProperty.of_isPullback (isPullback_torsionScheme_mapOver φ _) ‹_›
  have : AlgebraicGeometry.Etale (torsionScheme E' (ℓ ^ m.unop)).hom :=
    MorphismProperty.of_isPullback (isPullback_torsionScheme_mapOver φ _) ‹_›
  refine isIso_of_bijective_stalkPullback _ fun Ω _ _ y ↦ ?_
  have h : (symCohomology.comap φ.hom ℓ k).app m = (presheafToSheaf _ _).map
      (torsionSym.comap φ.hom (ℓ ^ m.unop) k) ≫ (sheafifyPush q).app _ := by
    simp only [symCohomology.comap, Functor.comp_obj]
    rfl
  rw [h]
  refine bijective_stalkPullback_sheafifyPush _ rfl (TorsionStalk.value E (ℓ ^ m.unop) k (y ≫ q))
    (TorsionStalk.value E' (ℓ ^ m.unop) k y) (AddCommGrpCat.ofHom (symModMap k dvd_rfl
      (torsionDual.comap φ.hom _ (W := Over.mk y) (𝟙 (Over.mk (y ≫ q))))))
    (TorsionStalk.bijective_value _ _ _ _) (TorsionStalk.bijective_value _ _ _ _)
    (bijective_symModMap _ _ _ (bijective_torsionDual_comap φ _ y)) fun V v ↦ ?_
  ext s
  let N := ℓ ^ m.unop
  have h1 : (torsionDual.map E' N (geomLift rfl v)).comp
      (torsionDual.comap φ.hom N (etaleBaseChangeFst q V)) =
        (torsionDual.comap φ.hom N (W := Over.mk y) (𝟙 (Over.mk (y ≫ q)))).comp
          (torsionDual.map E N v) :=
    torsionDual.comap_map φ.hom N _ _ _ _ (Over.OverMorphism.ext
      ((Category.id_comp _).trans (pullback.lift_fst _ _ _).symm))
  have h2 := congrArg (fun f ↦ symModMap k (dvd_refl N) f s) h1
  beta_reduce at h2
  rw [symModMap_comp k (dvd_refl N) (dvd_refl N), symModMap_comp k (dvd_refl N) (dvd_refl N)] at h2
  refine (congrArg (symModMap k (dvd_refl N) (torsionDual.comap φ.hom N (W := Over.mk y)
    (𝟙 (Over.mk (y ≫ q))))) (TorsionStalk.value_toPresheafFiber E N k (y ≫ q) v s)).trans
      (h2.symm.trans ?_)
  exact (TorsionStalk.value_toPresheafFiber E' N k y (geomLift rfl v) _).symm

end ComplementaryLemmas
