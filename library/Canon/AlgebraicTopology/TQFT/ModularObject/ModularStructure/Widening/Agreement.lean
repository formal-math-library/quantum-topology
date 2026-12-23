import Canon.AlgebraicTopology.TQFT.ModularObject.ModularStructure

universe w u v

namespace Bordism.ModularStructure

open CategoryTheory MonoidalCategory Idempotents Limits

/-- Helper lemma: two natural transformations out of an additive functor on the Cauchy
completion `Karoubi (Mat_ C)` agree as soon as they agree on the pure objects, the images of the
objects of `C`. Every object is a retract of a finite biproduct of pure objects.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §2.2, after Proposition 2.11. -/
theorem natTrans_ext_karoubi_mat {C : Type u} [Category.{v} C]
    [Preadditive C] {D : Type*} [Category D] [Preadditive D]
    {F G : Karoubi (Mat_ C) ⥤ D} [hF : F.Additive] (α β : F ⟶ G)
    (h : ∀ X : C, α.app ((toKaroubi (Mat_ C)).obj ((Mat_.embedding C).obj X)) =
      β.app ((toKaroubi (Mat_ C)).obj ((Mat_.embedding C).obj X))) : α = β := by
  have hM : ∀ Y : Mat_ C, α.app ((toKaroubi (Mat_ C)).obj Y) =
      β.app ((toKaroubi (Mat_ C)).obj Y) := by
    intro Y
    let e := Mat_.isoBiproductEmbedding Y
    let B := fun i => (Mat_.embedding C).obj (Y.X i)
    have h1 : 𝟙 ((toKaroubi (Mat_ C)).obj Y) = ∑ i, (toKaroubi (Mat_ C)).map
        (e.hom ≫ biproduct.π B i) ≫ (toKaroubi (Mat_ C)).map (biproduct.ι B i ≫ e.inv) := by
      have h0 : 𝟙 Y = ∑ i, (e.hom ≫ biproduct.π B i) ≫ (biproduct.ι B i ≫ e.inv) :=
        calc 𝟙 Y = e.hom ≫ 𝟙 _ ≫ e.inv := by simp
          _ = e.hom ≫ (∑ i, biproduct.π B i ≫ biproduct.ι B i) ≫ e.inv := by
            rw [biproduct.total]
          _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [← (toKaroubi (Mat_ C)).map_id, h0, Functor.map_sum]
      exact Finset.sum_congr rfl fun i _ => Functor.map_comp _ _ _
    have key : ∀ γ : F ⟶ G, γ.app ((toKaroubi (Mat_ C)).obj Y) = ∑ i,
        F.map ((toKaroubi (Mat_ C)).map (e.hom ≫ biproduct.π B i)) ≫
          γ.app ((toKaroubi (Mat_ C)).obj (B i)) ≫
            G.map ((toKaroubi (Mat_ C)).map (biproduct.ι B i ≫ e.inv)) := by
      intro γ
      have := congrArg (fun f => F.map f ≫ γ.app _) h1
      simp only [F.map_id, Category.id_comp, F.map_sum, Preadditive.sum_comp] at this
      rw [this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [F.map_comp, Category.assoc]
      congr 1
      exact γ.naturality _
    rw [key α, key β]
    simp only [B, h]
  ext P
  have key : ∀ γ : F ⟶ G, γ.app P = F.map P.decompId_i ≫
      γ.app ((toKaroubi (Mat_ C)).obj P.X) ≫ G.map P.decompId_p := by
    intro γ
    erw [← Category.assoc, γ.naturality, Category.assoc, ← G.map_comp, ← P.decompId, G.map_id,
      Category.comp_id]
  rw [key α, key β, hM]

/-- Helper lemma: on the pure object `c ⊠ d` the extension `τ ⊗̂ σ` is the image of
`τ_c ⊗ σ_d` under the inclusion into the completion.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.7. -/
theorem endo_app_pure {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] (τ : 𝟭 C ⟶ 𝟭 C) (σ : 𝟭 C ⟶ 𝟭 C) (c d : C) :
    (cauchyTensor.endo k τ σ).app (cauchyTensor.pure k c d) =
      (cauchyCompletion.incl k (LinearTensor k C C)).map
        (X := ⟨c, d⟩) (Y := ⟨c, d⟩) (τ.app c ⊗ₜ σ.app d) := by
  apply Karoubi.hom_ext
  unfold cauchyTensor.endo cauchyCompletion.centralExt
  erw [Idempotents.functorExtension₂_map_app_f]
  ext i j
  cases i
  cases j
  change ((fun i j => 𝟙 ((Mat_.embedding (LinearTensor k C C)).obj ⟨c, d⟩) i j ≫
      (τ.app c ⊗ₜ[k] σ.app d : (⟨c, d⟩ : LinearTensor k C C) ⟶ ⟨c, d⟩)) ≫
      𝟙 ((Mat_.embedding (LinearTensor k C C)).obj ⟨c, d⟩) :
        (Mat_.embedding (LinearTensor k C C)).obj ⟨c, d⟩ ⟶
          (Mat_.embedding (LinearTensor k C C)).obj ⟨c, d⟩) PUnit.unit PUnit.unit =
    (τ.app c ⊗ₜ[k] σ.app d : (⟨c, d⟩ : LinearTensor k C C) ⟶ ⟨c, d⟩)
  erw [Category.comp_id]
  dsimp only
  erw [Mat_.id_apply_self, Category.id_comp]

variable {k : Type w} [Field k]

/-- Helper lemma: the handle `ε† ; Z(pants)(τ ⊗̂ σ) ; ε` is natural in its object.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem handle_naturality (M : ModularData.{w, u} k) (τ σ : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier)
    {A B : M.S.carrier} (f : A ⟶ B) : f ≫ M.handle τ σ B = M.handle τ σ A ≫ f := by
  unfold ModularData.handle
  have h1 := M.copantsMul.unit.naturality f
  have h2 := (cauchyTensor.endo k τ σ).naturality (M.copants.map f)
  have h3 := M.mulCopants.counit.naturality f
  simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h1 h2 h3
  rw [reassoc_of% h1, ← Functor.map_comp_assoc, h2, Functor.map_comp_assoc, h3]
  simp only [Category.assoc]

/-- Helper lemma: whether the capped handle is the identity does not change along an
isomorphism of objects.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem cap_map_handle_eq_id_iff_of_iso (M : ModularData.{w, u} k)
    (τ σ : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier) {A B : M.S.carrier} (e : A ≅ B) :
    M.cap.map (M.handle τ σ A) = 𝟙 _ ↔ M.cap.map (M.handle τ σ B) = 𝟙 _ := by
  have hA : M.handle τ σ A = e.hom ≫ M.handle τ σ B ≫ e.inv := by
    rw [← Category.assoc, handle_naturality, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hB : M.handle τ σ B = e.inv ≫ M.handle τ σ A ≫ e.hom := by
    rw [← Category.assoc, handle_naturality, Category.assoc, e.inv_hom_id, Category.comp_id]
  constructor
  · intro h
    rw [hB, Functor.map_comp, Functor.map_comp, h, Category.id_comp, ← Functor.map_comp,
      e.inv_hom_id, CategoryTheory.Functor.map_id]
  · intro h
    rw [hA, Functor.map_comp, Functor.map_comp, h, Category.id_comp, ← Functor.map_comp,
      e.hom_inv_id, CategoryTheory.Functor.map_id]

/-- Anomaly-freeness (37), restated on generators: `IsAnomalyFree M` holds if and only if the
whiskered natural endomorphism of `Z(cup) ⋙ Z(cap)` given by `ε†`, then `θ` on the left leg, then
`ε` (the handle with `θ` and `𝟙`, made natural by the naturality of the handle) is the identity.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.11 (pdf p. 19). -/
theorem isAnomalyFree_iff_whiskered_handle_eq_id (M : ModularStructure.{w, u} k) :
    M.IsAnomalyFree ↔ Functor.whiskerLeft M.unit (Functor.whiskerRight
      ({ app := M.handle M.twist.hom (𝟙 _)
         naturality := fun _ _ f => handle_naturality M.toModularData _ _ f } :
        𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier) M.cap) = 𝟙 _ := by
  constructor
  · intro h
    ext V
    exact h V
  · intro h V
    exact congrArg (fun γ => γ.app V) h

/-- Helper lemma: on the pure object `c ⊠ d`, `Z(pants)(τ ⊗̂ σ)` is `τ_c ⊗ σ_d` conjugated by the
comparison of `Z(pants)` with the tensor product on pure objects.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem tensorLift_map_endo_pure (M : ModularData.{w, u} k)
    (τ σ : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier) (c d : M.S.carrier) :
    (tensorLift k M.S.carrier).map ((cauchyTensor.endo k τ σ).app (cauchyTensor.pure k c d)) =
      (cauchyCompletion.liftIso k M.S.carrier (tensorPure k M.S.carrier)).hom.app ⟨c, d⟩ ≫
        (tensorPure k M.S.carrier).map (X := ⟨c, d⟩) (Y := ⟨c, d⟩) (τ.app c ⊗ₜ σ.app d) ≫
          (cauchyCompletion.liftIso k M.S.carrier (tensorPure k M.S.carrier)).inv.app ⟨c, d⟩ := by
  erw [endo_app_pure]
  exact (NatIso.naturality_2 (cauchyCompletion.liftIso k M.S.carrier
    (tensorPure k M.S.carrier)) _).symm

/-- Helper lemma: the ribbon relation (27) on the pure object `c ⊠ d`, read through `Z(pants)`
and `Z(cap)`: `θ` on the left factor and `θ` on the right factor give the same capped map.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem cap_map_tensorLift_endo_twist_pure (M : ModularStructure.{w, u} k)
    (c d : M.S.carrier) :
    M.cap.map ((tensorLift k M.S.carrier).map
        ((cauchyTensor.endo k M.twist.hom (𝟙 _)).app (cauchyTensor.pure k c d))) =
      M.cap.map ((tensorLift k M.S.carrier).map
        ((cauchyTensor.endo k (𝟙 _) M.twist.hom).app (cauchyTensor.pure k c d))) := by
  have key : M.cap.map ((tensorPure k M.S.carrier).map (X := ⟨c, d⟩) (Y := ⟨c, d⟩)
      (M.twist.hom.app c ⊗ₜ NatTrans.app (𝟙 (𝟭 M.S.carrier)) d)) =
      M.cap.map ((tensorPure k M.S.carrier).map (X := ⟨c, d⟩) (Y := ⟨c, d⟩)
        (NatTrans.app (𝟙 (𝟭 M.S.carrier)) c ⊗ₜ M.twist.hom.app d)) := by
    simp only [tensorPure, TensorProduct.lift.tmul, LinearMap.mk₂_apply, NatTrans.id_app,
      Functor.id_obj, tensorHom_id, id_tensorHom]
    exact M.ribbon c d
  have hc : ∀ {P Q : M.S.carrier} (a : Q ⟶ P) (x y : P ⟶ P) (b : P ⟶ Q),
      M.cap.map x = M.cap.map y → M.cap.map (a ≫ x ≫ b) = M.cap.map (a ≫ y ≫ b) := by
    intro P Q a x y b h
    rw [Functor.map_comp, Functor.map_comp, h, ← Functor.map_comp, ← Functor.map_comp]
  rw [tensorLift_map_endo_pure, tensorLift_map_endo_pure]
  exact hc _ _ _ _ key

/-- Helper lemma: the same on every object of `S ⊗̂ S`, by additivity of `Z(pants) ⋙ Z(cap)` on
the Cauchy completion.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem cap_map_tensorLift_endo_twist (M : ModularStructure.{w, u} k)
    (Y : (cauchyTensor k M.S.carrier M.S.carrier).carrier) :
    M.cap.map ((tensorLift k M.S.carrier).map
        ((cauchyTensor.endo k M.twist.hom (𝟙 _)).app Y)) =
      M.cap.map ((tensorLift k M.S.carrier).map
        ((cauchyTensor.endo k (𝟙 _) M.twist.hom).app Y)) := by
  have hext := natTrans_ext_karoubi_mat (C := LinearTensor k M.S.carrier M.S.carrier)
    (F := 𝟭 _ ⋙ tensorLift k M.S.carrier ⋙ M.cap) (G := 𝟭 _ ⋙ tensorLift k M.S.carrier ⋙ M.cap)
    (hF := (inferInstance : (𝟭 _ ⋙ tensorLift k M.S.carrier ⋙ M.cap).Additive))
    (Functor.whiskerRight (cauchyTensor.endo k M.twist.hom (𝟙 _)) (tensorLift k _ ⋙ M.cap))
    (Functor.whiskerRight (cauchyTensor.endo k (𝟙 _) M.twist.hom) (tensorLift k _ ⋙ M.cap))
    (fun X => cap_map_tensorLift_endo_twist_pure M X.fst X.snd)
  exact congrArg (fun γ => γ.app Y) hext

/-- The leg does not matter, at every object: by the ribbon relation (27), the capped handle
with `θ` on the left leg equals the capped handle with `θ` on the right leg.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.11 (pdf p. 19). -/
theorem cap_map_handle_twist_left_eq_right (M : ModularStructure.{w, u} k) (A : M.S.carrier) :
    M.cap.map (M.handle M.twist.hom (𝟙 _) A) = M.cap.map (M.handle (𝟙 _) M.twist.hom A) := by
  unfold ModularData.handle
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    cap_map_tensorLift_endo_twist]

/-- The leg does not matter in anomaly-freeness (37): at the unit object `𝟙_ S`, the capped
handle with `θ` on the left leg equals the capped handle with `θ` on the right leg, from the
ribbon relation (27).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.11 (pdf p. 19). -/
theorem cap_map_handle_twist_left_eq_right_tensorUnit (M : ModularStructure.{w, u} k) :
    M.cap.map (M.handle M.twist.hom (𝟙 _) (𝟙_ _)) =
      M.cap.map (M.handle (𝟙 _) M.twist.hom (𝟙_ _)) :=
  cap_map_handle_twist_left_eq_right M _

/-- Helper lemma: for any decorations `τ`, `σ` of the legs, the capped handle at `𝟙_ S` is the
identity if and only if the capped handle at `Z(cup)(V)` is the identity for every object `V`
of `Vect_k`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §5 (p. 31, prose). -/
theorem cap_map_handle_tensorUnit_eq_id_iff_forall_unit_obj (M : ModularData.{w, u} k)
    (τ σ : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier) :
    M.cap.map (M.handle τ σ (𝟙_ _)) = 𝟙 _ ↔ ∀ V : (unitCategory k).carrier,
      M.cap.map (M.handle τ σ (M.unit.obj V)) = 𝟙 _ := by
  have hpt : ∀ X : SingleObj k, M.cap.map (M.handle τ σ (𝟙_ _)) = 𝟙 _ ↔
      M.cap.map (M.handle τ σ
        (M.unit.obj ((cauchyCompletion.incl k (SingleObj k)).obj X))) = 𝟙 _ :=
    fun X => (cap_map_handle_eq_id_iff_of_iso M _ _ (M.unitIso.app X)).symm
  constructor
  · intro h V
    let η : 𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier :=
      { app := M.handle τ σ
        naturality := fun _ _ f => handle_naturality M _ _ f }
    have := natTrans_ext_karoubi_mat (C := SingleObj k)
      (F := M.unit ⋙ 𝟭 _ ⋙ M.cap) (G := M.unit ⋙ 𝟭 _ ⋙ M.cap)
      (hF := (inferInstance : (M.unit ⋙ 𝟭 _ ⋙ M.cap).Additive))
      (Functor.whiskerLeft M.unit (Functor.whiskerRight η M.cap)) (𝟙 _)
      (fun X => (hpt X).1 h)
    exact congrArg (fun γ => γ.app V) this
  · intro h
    exact (hpt (SingleObj.star k)).2 (h _)

/-- Anomaly-freeness (37) with `θ` on the right leg instead of the left: the two forms of the
relation are equivalent.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.11 (pdf p. 19). -/
theorem isAnomalyFree_iff_right_leg (M : ModularStructure.{w, u} k) :
    M.IsAnomalyFree ↔ M.cap.map (M.handle (𝟙 _) M.twist.hom (𝟙_ _)) = 𝟙 _ := by
  rw [← cap_map_handle_twist_left_eq_right_tensorUnit]
  exact (cap_map_handle_tensorUnit_eq_id_iff_forall_unit_obj M.toModularData _ _).symm

/-- Anomaly-freeness (condition (37)), stated on generators, with `θ` on the right leg:
`IsAnomalyFree M` holds if and only if the whiskered natural endomorphism of `Z(cup) ⋙ Z(cap)`
given by `ε†`, then `θ` on the right leg, then `ε` is the identity.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 3.11 (pdf p. 19). -/
theorem isAnomalyFree_iff_whiskered_handle_right_eq_id (M : ModularStructure.{w, u} k) :
    M.IsAnomalyFree ↔ Functor.whiskerLeft M.unit (Functor.whiskerRight
      ({ app := M.handle (𝟙 _) M.twist.hom
         naturality := fun _ _ f => handle_naturality M.toModularData _ _ f } :
        𝟭 M.S.carrier ⟶ 𝟭 M.S.carrier) M.cap) = 𝟙 _ := by
  rw [isAnomalyFree_iff_right_leg, cap_map_handle_tensorUnit_eq_id_iff_forall_unit_obj]
  constructor
  · intro h
    ext V
    exact h V
  · intro h V
    exact congrArg (fun γ => γ.app V) h

end Bordism.ModularStructure
