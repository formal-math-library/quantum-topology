/-
No disc beside a disc, for labels changed along an isomorphism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachFirstTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelChange

/-!
# Units of labelled discs

No disc beside a disc is natural in the disc, so when it is a unit of labelled discs it is one for
isomorphic labels.

* `LastNoneData.unitDisc_natural`, `FirstNoneData.unitDisc_natural`: the naturality.
* `LastNoneData.unitDisc_relabel`, `FirstNoneData.unitDisc_relabel`: the units for new labels.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.AttachSite

universe v u vC uC uA

open Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {D : F.DiscOperations}
  {O : AttachSite D}

/-- No disc after a disc is natural in the disc. -/
theorem LastNoneData.unitDisc_natural (T : O.LastNoneData) {a a' : F.obj D.disc} (g : a ⟶ a') :
    (T.unitDisc a).hom ≫ g = (D.mul.map g).app D.one ≫ (T.unitDisc a').hom := by
  have hq : lift g ≫ T.addOneMor a' = T.addOneMor a ≫ D.pair.liftMap g (𝟙 D.one) := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        show T.addOneMor a' ≫ D.pair.proj₁ _ _ = _ from D.pair.toPair_proj₁ _ _ _ _ _ _ _,
        reassoc_of% (show T.addOneMor a ≫ D.pair.proj₁ _ _ = _ from
          D.pair.toPair_proj₁ _ _ _ _ _ _ _), Category.comp_id]
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        show T.addOneMor a' ≫ D.pair.proj₂ _ _ = _ from D.pair.toPair_proj₂ _ _ _ _ _ _ _,
        reassoc_of% (show T.addOneMor a ≫ D.pair.proj₂ _ _ = _ from
          D.pair.toPair_proj₂ _ _ _ _ _ _ _), lift_id, Category.comp_id, ← Category.assoc]
      exact congrArg (· ≫ D.toOne) (D.point_ext _ _)
  have hm : (T.addOneMor a ≫ D.toMul a D.one) ≫ lift ((D.mul.map g).app D.one) =
      lift g ≫ T.addOneMor a' ≫ D.toMul a' D.one := by
    rw [Category.assoc, ← Category.assoc (lift g), hq, Category.assoc]
    refine congrArg (T.addOneMor a ≫ ·) (((D.pair.liftMap_toAlong D.mulMap g (𝟙 D.one)).trans
      (congrArg (fun t => D.toMul a D.one ≫ lift t) ?_)).symm)
    refine (D.pair.map_value_eq D.mulMap g (𝟙 D.one)).trans ?_
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact pathCompare_natural (n := T.addOneMor a ≫ D.toMul a D.one)
    (n' := 𝟙 (⟨D.disc, a⟩ : F.Elements)) (m := T.addOneMor a' ≫ D.toMul a' D.one)
    (m' := 𝟙 (⟨D.disc, a'⟩ : F.Elements)) (lift g) T.unitDiscPath T.unitDiscPath hm
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun _ => (Category.id_comp _).symm

variable {A : Type uA} [Category.{v} A] [MonoidalCategory A] {ℓ I : A ⥤ F.obj D.disc}
  (η : ℓ ≅ I) (m : ∀ a b : A, (D.mul.obj (ℓ.obj a)).obj (ℓ.obj b) ≅ ℓ.obj (a ⊗ b))
  {u : D.one ⟶ ℓ.obj (𝟙_ A)}

/-- A right unit of labelled discs is one for isomorphic labels. -/
theorem LastNoneData.unitDisc_relabel (T : O.LastNoneData) {a : A}
    (h : (T.unitDisc (ℓ.obj a)).hom =
      (D.mul.obj (ℓ.obj a)).map u ≫ (m a (𝟙_ A)).hom ≫ ℓ.map (ρ_ a).hom) :
    (T.unitDisc (I.obj a)).hom = (D.mul.obj (I.obj a)).map (u ≫ η.hom.app (𝟙_ A)) ≫
      (D.relabelMul η m a (𝟙_ A)).hom ≫ I.map (ρ_ a).hom := by
  rw [← cancel_epi ((D.mul.map (η.hom.app a)).app D.one), ← T.unitDisc_natural, h,
    Functor.map_comp]
  simp only [Category.assoc, η.hom.naturality]
  rw [← NatTrans.naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  have := D.map_relabelMul η m a (𝟙_ A)
  simp only [Category.assoc] at this
  rw [reassoc_of% this]

/-- No disc before a disc is natural in the disc. -/
theorem FirstNoneData.unitDisc_natural (T : O.FirstNoneData) {b b' : F.obj D.disc} (g : b ⟶ b') :
    (T.unitDisc b).hom ≫ g = (D.mul.obj D.one).map g ≫ (T.unitDisc b').hom := by
  have hq : lift g ≫ T.addOneMor b' = T.addOneMor b ≫ D.pair.liftMap (𝟙 D.one) g := by
    refine (D.pair.isPairing _ _).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
        show T.addOneMor b' ≫ D.pair.proj₁ _ _ = _ from D.pair.toPair_proj₁ _ _ _ _ _ _ _,
        reassoc_of% (show T.addOneMor b ≫ D.pair.proj₁ _ _ = _ from
          D.pair.toPair_proj₁ _ _ _ _ _ _ _), lift_id, Category.comp_id, ← Category.assoc]
      exact congrArg (· ≫ D.toOne) (D.point_ext _ _)
    · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
        show T.addOneMor b' ≫ D.pair.proj₂ _ _ = _ from D.pair.toPair_proj₂ _ _ _ _ _ _ _,
        reassoc_of% (show T.addOneMor b ≫ D.pair.proj₂ _ _ = _ from
          D.pair.toPair_proj₂ _ _ _ _ _ _ _), Category.comp_id]
  have hm : (T.addOneMor b ≫ D.toMul D.one b) ≫ lift ((D.mul.obj D.one).map g) =
      lift g ≫ T.addOneMor b' ≫ D.toMul D.one b' := by
    rw [Category.assoc, ← Category.assoc (lift g), hq, Category.assoc]
    exact congrArg (T.addOneMor b ≫ ·) (D.pair.liftMap_id_toAlong D.mulMap g).symm
  exact pathCompare_natural (n := T.addOneMor b ≫ D.toMul D.one b)
    (n' := 𝟙 (⟨D.disc, b⟩ : F.Elements)) (m := T.addOneMor b' ≫ D.toMul D.one b')
    (m' := 𝟙 (⟨D.disc, b'⟩ : F.Elements)) (lift g) T.unitDiscPath T.unitDiscPath hm
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun _ => (Category.id_comp _).symm

/-- A left unit of labelled discs is one for isomorphic labels. -/
theorem FirstNoneData.unitDisc_relabel (T : O.FirstNoneData) {b : A}
    (h : (T.unitDisc (ℓ.obj b)).hom =
      (D.mul.map u).app (ℓ.obj b) ≫ (m (𝟙_ A) b).hom ≫ ℓ.map (λ_ b).hom) :
    (T.unitDisc (I.obj b)).hom = (D.mul.map (u ≫ η.hom.app (𝟙_ A))).app (I.obj b) ≫
      (D.relabelMul η m (𝟙_ A) b).hom ≫ I.map (λ_ b).hom := by
  rw [← cancel_epi ((D.mul.obj D.one).map (η.hom.app b)), ← T.unitDisc_natural, h,
    Functor.map_comp, NatTrans.comp_app]
  simp only [Category.assoc, η.hom.naturality]
  rw [NatTrans.naturality_assoc, NatTrans.naturality_assoc]
  refine congrArg (_ ≫ ·) ?_
  have := D.map_relabelMul η m (𝟙_ A) b
  simp only [Category.assoc] at this
  rw [reassoc_of% this]

end FactorizationHomology.Bridge.DiskFunctor.AttachSite

end
