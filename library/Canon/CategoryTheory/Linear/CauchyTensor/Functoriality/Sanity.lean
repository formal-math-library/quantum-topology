import Canon.CategoryTheory.Linear.CauchyTensor.Functoriality
import Canon.CategoryTheory.Linear.CauchyTensor.Sanity

noncomputable section

universe u v u' v'

open CategoryTheory Idempotents
open scoped TensorProduct

namespace CategoryTheory.CauchyTensorSanity

open CauchyCompletionSanity

variable (k : Type) [Field k]

/-- Characterisation: `τ ⊗̂ σ` is `τ_c ⊗ σ_d` on `c ⊠ d`. -/
theorem endo_app_pure {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    (τ : 𝟭 C ⟶ 𝟭 C) (σ : 𝟭 D ⟶ 𝟭 D) (c : C) (d : D) :
    (cauchyTensor.endo k τ σ).app (cauchyTensor.pure k c d) =
      (cauchyCompletion.incl k (LinearTensor k C D)).map
        (τ.app c ⊗ₜ[k] σ.app d : (⟨c, d⟩ : LinearTensor k C D) ⟶ ⟨c, d⟩) := by
  apply Karoubi.hom_ext
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  exact embedding_diag_apply (⟨c, d⟩ : LinearTensor k C D) (τ.app c ⊗ₜ[k] σ.app d)

/-- Characterisation: `F ⊗̂ G` sends `i (f ⊗ g)` to `F f ⊗ G g`. -/
theorem map_map_incl {C C' : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [Category.{v} C'] [Preadditive C'] [Linear k C']
    {D D' : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
    [Category.{v'} D'] [Preadditive D'] [Linear k D']
    (F : C ⥤ C') [F.Additive] [F.Linear k] (G : D ⥤ D') [G.Additive] [G.Linear k]
    {c c₂ : C} {d d₂ : D} (f : c ⟶ c₂) (g : d ⟶ d₂) :
    ((cauchyTensor.map k F G).map ((cauchyCompletion.incl k (LinearTensor k C D)).map
      (f ⊗ₜ[k] g : (⟨c, d⟩ : LinearTensor k C D) ⟶ ⟨c₂, d₂⟩))).f PUnit.unit PUnit.unit =
      (F.map f ⊗ₜ[k] G.map g : (⟨F.obj c, G.obj d⟩ : LinearTensor k C' D') ⟶
        ⟨F.obj c₂, G.obj d₂⟩) :=
  TensorProduct.map_tmul _ _ _ _

/-- Characterisation on a test object: `𝟙 ⊗̂ 0` on `SingleObj ℚ` is `0` on `⋆ ⊠ ⋆`; an `endo`
that drops `σ` (gives `τ ⊗ 1`) gives `1 ⊗ 1 ≠ 0` there. -/
theorem endo_one_zero_app_pure :
    (cauchyTensor.endo ℚ (𝟙 (𝟭 (SingleObj ℚ))) (0 : 𝟭 (SingleObj ℚ) ⟶ 𝟭 (SingleObj ℚ))).app
      (cauchyTensor.pure ℚ (SingleObj.star ℚ) (SingleObj.star ℚ)) = 0 := by
  rw [endo_app_pure, NatTrans.app_zero, TensorProduct.tmul_zero, Functor.map_zero]; rfl

end CategoryTheory.CauchyTensorSanity

/-! ### Tests of `F ⊗̂ G` -/

namespace CategoryTheory.CauchyTensorMapSanity

open Limits CauchyTensorSanity

universe w

variable (k : Type w) [Field k]
  {C C' C'' : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Category.{v} C'] [Preadditive C'] [Linear k C'] [Category.{v} C''] [Preadditive C'']
  [Linear k C'']
  {D D' D'' : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [Category.{v'} D'] [Preadditive D'] [Linear k D'] [Category.{v'} D''] [Preadditive D'']
  [Linear k D'']
  (F : C ⥤ C') [F.Additive] [F.Linear k] (G : D ⥤ D') [G.Additive] [G.Linear k]
  (F' : C' ⥤ C'') [F'.Additive] [F'.Linear k] (G' : D' ⥤ D'') [G'.Additive] [G'.Linear k]

/-- Value: `F ⊗̂ G` sends the pure object `c ⊠ d` to an object isomorphic to `F c ⊠ G d`. -/
theorem nonempty_map_obj_pure_iso (c : C) (d : D) :
    Nonempty ((cauchyTensor.map k F G).obj (cauchyTensor.pure k c d) ≅
      cauchyTensor.pure k (F.obj c) (G.obj d)) := by
  have h : ((cauchyTensor.map k F G).obj (cauchyTensor.pure k c d)).p =
      (cauchyTensor.pure k (F.obj c) (G.obj d)).p :=
    (LinearTensor.prodMap k F G).mapMat_.map_id _
  refine ⟨eqToIso (Karoubi.ext rfl ?_)⟩
  erw [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact h

/-- Property: `⊗̂` respects composition of functors. -/
theorem map_comp_map {X Y : (cauchyTensor k C D).carrier} (f : X ⟶ Y) :
    ((cauchyTensor.map k (F ⋙ F') (G ⋙ G')).map f).f =
      ((cauchyTensor.map k F G ⋙ cauchyTensor.map k F' G').map f).f :=
  Mat_.hom_ext _ _ fun i j => by
    change TensorProduct.map ((F ⋙ F').mapLinearMap k) ((G ⋙ G').mapLinearMap k) (f.f i j) =
      TensorProduct.map (F'.mapLinearMap k) (G'.mapLinearMap k)
        (TensorProduct.map (F.mapLinearMap k) (G.mapLinearMap k) (f.f i j))
    induction f.f i j using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl

/-- Property: the functor induced by the identity functors is the identity on morphisms. -/
theorem map_id_map {X Y : (cauchyTensor k C D).carrier} (f : X ⟶ Y) :
    ((cauchyTensor.map k (𝟭 C) (𝟭 D)).map f).f = f.f :=
  Mat_.hom_ext _ _ fun i j => by
    change TensorProduct.map ((𝟭 C).mapLinearMap k) ((𝟭 D).mapLinearMap k) (f.f i j) = f.f i j
    induction f.f i j using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl

end CategoryTheory.CauchyTensorMapSanity

namespace CategoryTheory.CauchyTensorMapSanity

open Limits CauchyTensorSanity

/-- The projection `SingleObj (ℚ × ℚ) ⥤ SingleObj ℚ` onto the first factor. -/
def fstFunctor : SingleObj (ℚ × ℚ) ⥤ SingleObj ℚ where
  obj _ := SingleObj.star ℚ
  map f := (f : ℚ × ℚ).1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : fstFunctor.Additive where map_add := rfl

instance : fstFunctor.Linear ℚ where map_smul _ _ := rfl

/-- The image in `SingleObj (ℚ × ℚ) ⊗̂ SingleObj ℚ` of an idempotent `e ⊗ 1`. -/
def idemImage (e : ℚ × ℚ) (he : e * e = e) :
    (cauchyTensor ℚ (SingleObj (ℚ × ℚ)) (SingleObj ℚ)).carrier :=
  (⟨(Mat_.embedding (LinearTensor ℚ (SingleObj (ℚ × ℚ)) (SingleObj ℚ))).obj
      ⟨SingleObj.star _, SingleObj.star _⟩,
    (Mat_.embedding _).map (e ⊗ₜ[ℚ] (1 : ℚ) :
      (⟨SingleObj.star _, SingleObj.star _⟩ : LinearTensor ℚ (SingleObj (ℚ × ℚ)) (SingleObj ℚ)) ⟶
        ⟨SingleObj.star _, SingleObj.star _⟩), by
    rw [← Functor.map_comp]
    congr 1
    change (e * e) ⊗ₜ[ℚ] ((1 : ℚ) * 1) = e ⊗ₜ[ℚ] (1 : ℚ)
    rw [he, mul_one]⟩ : Karoubi (Mat_ (LinearTensor ℚ (SingleObj (ℚ × ℚ)) (SingleObj ℚ))))

/-- Value on an object which is no pure object: the first projection kills the image of
`(0, 1) ⊗ 1`, whose identity is not zero. -/
theorem map_idemImage_snd :
    ((cauchyTensor.map ℚ fstFunctor (𝟭 (SingleObj ℚ))).obj (idemImage (0, 1) (by simp))).p = 0 :=
  Mat_.hom_ext _ _ fun _ _ => by
    change TensorProduct.map (fstFunctor.mapLinearMap ℚ) ((𝟭 (SingleObj ℚ)).mapLinearMap ℚ)
      (((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = _
    rw [TensorProduct.map_tmul]
    exact TensorProduct.zero_tmul _ _

/-- Value: the first projection keeps the image of `(1, 0) ⊗ 1`; its image has idempotent the
identity of the pure object, so is not zero. -/
theorem map_idemImage_fst_ne_zero :
    ((cauchyTensor.map ℚ fstFunctor (𝟭 (SingleObj ℚ))).obj (idemImage (1, 0) (by simp))).p ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun h PUnit.unit) PUnit.unit
  change TensorProduct.map (fstFunctor.mapLinearMap ℚ) ((𝟭 (SingleObj ℚ)).mapLinearMap ℚ)
    (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (0 : ℚ ⊗[ℚ] ℚ) at h1
  rw [TensorProduct.map_tmul] at h1
  have h2 := congrArg (TensorProduct.lid ℚ ℚ) h1
  rw [TensorProduct.lid_tmul, map_zero] at h2
  exact one_ne_zero ((one_mul (1 : ℚ)).symm.trans h2)

end CategoryTheory.CauchyTensorMapSanity

/-! ### Tests of `α ⊗̂ β` -/

namespace CategoryTheory.CauchyTensorMapSanity

open Limits CauchyTensorSanity

universe w

variable {k : Type w} [Field k]
  {C C' : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Category.{v} C'] [Preadditive C'] [Linear k C']
  {D D' : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [Category.{v'} D'] [Preadditive D'] [Linear k D']
  {F F' F'' : C ⥤ C'} [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k]
  [F''.Additive] [F''.Linear k]
  {G G' G'' : D ⥤ D'} [G.Additive] [G.Linear k] [G'.Additive] [G'.Linear k]
  [G''.Additive] [G''.Linear k]

/-- The diagonal entries of a transformation placed on matrices. -/
theorem mapMatNatTrans_apply_self {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'}
    [Category.{v} B] [Preadditive B] {P Q : A ⥤ B} [P.Additive] [Q.Additive] (θ : P ⟶ Q)
    (M : Mat_ A) (i : M.ι) : (mapMatNatTrans θ).app M i i = θ.app (M.X i) := by
  change P.map ((𝟙 M : M ⟶ M) i i) ≫ θ.app (M.X i) = _
  rw [Mat_.id_apply_self, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The entries off the diagonal vanish. -/
theorem mapMatNatTrans_apply_of_ne {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'}
    [Category.{v} B] [Preadditive B] {P Q : A ⥤ B} [P.Additive] [Q.Additive] (θ : P ⟶ Q)
    (M : Mat_ A) (i j : M.ι) (h : i ≠ j) : (mapMatNatTrans θ).app M i j = 0 := by
  change P.map ((𝟙 M : M ⟶ M) i j) ≫ θ.app (M.X j) = _
  rw [Mat_.id_apply_of_ne _ _ _ h]
  exact (congrArg (· ≫ _) (P.map_zero _ _)).trans zero_comp

/-- Value: on the pure object `c ⊠ d` the transformation `α ⊗̂ β` is `α_c ⊗ β_d`. -/
theorem map₂_app_pure (α : F ⟶ F') (β : G ⟶ G') (c : C) (d : D) :
    (((cauchyTensor.map₂ α β).app (cauchyTensor.pure k c d)).f PUnit.unit PUnit.unit :
      (⟨F.obj c, G.obj d⟩ : LinearTensor k C' D') ⟶ ⟨F'.obj c, G'.obj d⟩) =
      (α.app c ⊗ₜ[k] β.app d : (⟨F.obj c, G.obj d⟩ : LinearTensor k C' D') ⟶
        ⟨F'.obj c, G'.obj d⟩) := by
  let M := (Mat_.embedding (LinearTensor k C D)).obj ⟨c, d⟩
  change (((LinearTensor.prodMap k F G).mapMat_.map (𝟙 M)) ≫
    (mapMatNatTrans (LinearTensor.prodMap₂ α β)).app M) PUnit.unit PUnit.unit = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact mapMatNatTrans_apply_self _ M _

/-- An identity transformation placed on matrices is the identity. -/
theorem mapMatNatTrans_id {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'}
    [Category.{v} B] [Preadditive B] {P : A ⥤ B} [P.Additive] :
    mapMatNatTrans (𝟙 P) = 𝟙 P.mapMat_ := by
  refine NatTrans.ext (funext fun M => ?_)
  refine Mat_.hom_ext _ _ fun (i j : M.ι) => ?_
  by_cases hij : i = j
  · subst hij
    exact (mapMatNatTrans_apply_self (𝟙 P) M i).trans (Mat_.id_apply_self (P.mapMat_.obj M) i).symm
  · exact (mapMatNatTrans_apply_of_ne (𝟙 P) M i j hij).trans
      (Mat_.id_apply_of_ne (P.mapMat_.obj M) i j hij).symm

/-- Placing transformations on matrices respects their composition. -/
theorem mapMatNatTrans_comp {A : Type u} [Category.{v} A] [Preadditive A] {B : Type u'}
    [Category.{v} B] [Preadditive B] {P Q R : A ⥤ B} [P.Additive] [Q.Additive] [R.Additive]
    (θ : P ⟶ Q) (η : Q ⟶ R) :
    mapMatNatTrans (θ ≫ η) = mapMatNatTrans θ ≫ mapMatNatTrans η := by
  refine NatTrans.ext (funext fun M => Mat_.hom_ext _ _ fun (i j : M.ι) => ?_)
  change _ = ∑ b : M.ι, (mapMatNatTrans θ).app M i b ≫ (mapMatNatTrans η).app M b j
  rw [Finset.sum_eq_single i (fun b _ hb => ?_) (fun hi => absurd (Finset.mem_univ _) hi),
    mapMatNatTrans_apply_self θ M i]
  · by_cases hij : i = j
    · subst hij
      rw [mapMatNatTrans_apply_self η M i]
      exact mapMatNatTrans_apply_self (θ ≫ η) M i
    · rw [mapMatNatTrans_apply_of_ne η M i j hij]
      exact (mapMatNatTrans_apply_of_ne (θ ≫ η) M i j hij).trans comp_zero.symm
  · rw [mapMatNatTrans_apply_of_ne θ M i b (Ne.symm hb), zero_comp]

/-- Property: `⊗̂` takes a pair of identity transformations to the identity. -/
theorem map₂_id : cauchyTensor.map₂ (k := k) (𝟙 F) (𝟙 G) = 𝟙 _ := by
  have h : mapMatNatTrans (LinearTensor.prodMap₂ (k := k) (𝟙 F) (𝟙 G)) = 𝟙 _ :=
    (congrArg mapMatNatTrans (NatTrans.ext rfl :
      LinearTensor.prodMap₂ (k := k) (𝟙 F) (𝟙 G) = 𝟙 _)).trans mapMatNatTrans_id
  exact (congrArg _ h).trans (CategoryTheory.Functor.map_id _ _)

/-- Pure tensors compose factor by factor. -/
theorem tmul_comp_tmul {x y z : LinearTensor k C' D'} (a : x.fst ⟶ y.fst) (b : x.snd ⟶ y.snd)
    (a' : y.fst ⟶ z.fst) (b' : y.snd ⟶ z.snd) :
    CategoryStruct.comp (X := x) (Y := y) (Z := z) (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b') =
      (a ≫ a') ⊗ₜ[k] (b ≫ b') := by
  change LinearTensor.compₗ x y z (a ⊗ₜ[k] b) (a' ⊗ₜ[k] b') = _
  simp [LinearTensor.compₗ]

/-- Property: `⊗̂` respects the composition of natural transformations. -/
theorem map₂_comp (α : F ⟶ F') (α' : F' ⟶ F'') (β : G ⟶ G') (β' : G' ⟶ G'') :
    cauchyTensor.map₂ (k := k) (α ≫ α') (β ≫ β') =
      cauchyTensor.map₂ α β ≫ cauchyTensor.map₂ α' β' := by
  have h : LinearTensor.prodMap₂ (k := k) (α ≫ α') (β ≫ β') =
      LinearTensor.prodMap₂ α β ≫ LinearTensor.prodMap₂ α' β' := by
    refine NatTrans.ext (funext fun p => ?_)
    exact (tmul_comp_tmul (x := ⟨F.obj p.fst, G.obj p.snd⟩) (y := ⟨F'.obj p.fst, G'.obj p.snd⟩)
      (z := ⟨F''.obj p.fst, G''.obj p.snd⟩) (α.app p.fst) (β.app p.snd) (α'.app p.fst)
      (β'.app p.snd)).symm
  unfold cauchyTensor.map₂
  rw [h, mapMatNatTrans_comp, CategoryTheory.Functor.map_comp]
  rfl

/-- Link: between identity functors `α ⊗̂ β` is `endo`, at every object and not only at pure
ones. -/
theorem endo_app_eq_map₂ (τ : 𝟭 C ⟶ 𝟭 C) (σ : 𝟭 D ⟶ 𝟭 D)
    (P : (cauchyTensor k C D).carrier) :
    ((cauchyTensor.endo k τ σ).app P).f = ((cauchyTensor.map₂ τ σ).app P).f := by
  have hid : ∀ {p q : LinearTensor k C D} (φ : p ⟶ q),
      (LinearTensor.prodMap k (𝟭 C) (𝟭 D)).map φ = φ := fun {p q} φ => by
    change TensorProduct.map ((𝟭 C).mapLinearMap k) ((𝟭 D).mapLinearMap k) φ = φ
    induction φ using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
    | tmul a b => rfl
  refine Mat_.hom_ext _ _ fun (i j : P.X.ι) => ?_
  refine ((Mat_.comp_apply _ _ i j).trans ?_).trans (Mat_.comp_apply _ _ i j).symm
  refine Finset.sum_congr rfl fun b _ => congrArg₂ (fun x y => x ≫ y) (hid _).symm ?_
  exact congrArg (fun x => x ≫ _) (hid _).symm

/-- Value of `⊗` against `×`: the identity functors keep the nine-dimensional endomorphism algebra
of `⋆ ⊠ ⋆` over `ℚ³`. -/
theorem finrank_end_map_pure :
    Module.finrank ℚ
      ((cauchyTensor.map ℚ (𝟭 (SingleObj (Fin 3 → ℚ))) (𝟭 (SingleObj (Fin 3 → ℚ)))).obj
          (cauchyTensor.pure ℚ (SingleObj.star (Fin 3 → ℚ)) (SingleObj.star (Fin 3 → ℚ))) ⟶
        (cauchyTensor.map ℚ (𝟭 (SingleObj (Fin 3 → ℚ))) (𝟭 (SingleObj (Fin 3 → ℚ)))).obj
          (cauchyTensor.pure ℚ (SingleObj.star (Fin 3 → ℚ)) (SingleObj.star (Fin 3 → ℚ)))) = 9 := by
  obtain ⟨e⟩ := nonempty_map_obj_pure_iso ℚ (𝟭 (SingleObj (Fin 3 → ℚ))) (𝟭 (SingleObj (Fin 3 → ℚ)))
    (SingleObj.star _) (SingleObj.star _)
  exact (Linear.homCongr ℚ e e).finrank_eq.trans (finrank_end_pure ℚ)

end CategoryTheory.CauchyTensorMapSanity

end
