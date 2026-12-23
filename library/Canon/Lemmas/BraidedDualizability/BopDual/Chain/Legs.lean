/-
The two legs of the functor that composes a zigzag, and the transport of crossings to it.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Chain.Mult
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.PrTensor.CentralFunctor

/-!
# The legs of the chain functor

For monoidal functors `K₁ : C ⥤ Q`, `K₂ : D ⥤ Q` into a braided category and `m : Q ⥤ E`, the
chain functor is `(c, d) ↦ m (K₁ c ⊗ K₂ d)`. Its two legs are `K₁ ⋙ m` and `K₂ ⋙ m`, and the
crossings of central objects through them are those of their images in `Q`, continued by the
braiding of `Q`.
-/

namespace BraidedDualizability.Chain

open CategoryTheory MonoidalCategory PrTensor BrDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

section Legs

attribute [local instance] sectLMonoidal sectRMonoidal sectLCompMonoidal sectRCompMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {Q : Type u₃} [Category.{v₃} Q] [MonoidalCategory Q] [BraidedCategory Q]
  {E : Type u₄} [Category.{v₄} E] [MonoidalCategory E]
  (K₁ : C ⥤ Q) [K₁.Monoidal] (K₂ : D ⥤ Q) [K₂.Monoidal] (m : Q ⥤ E) [m.Monoidal]

/-- The functor `(c, d) ↦ m (K₁ c ⊗ K₂ d)`. -/
abbrev chain : C × D ⥤ E :=
  (K₁.prod K₂ ⋙ tensor Q) ⋙ m

/-- The first leg `c ↦ m (K₁ c ⊗ K₂ 𝟙)` is `K₁ ⋙ m`. -/
noncomputable def chainLeft : Prod.sectL C (𝟙_ D) ⋙ chain K₁ K₂ m ≅ K₁ ⋙ m :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (PrTensorLemmas.sectLCompProdCompTensorIso K₁ K₂) m

/-- The second leg `d ↦ m (K₁ 𝟙 ⊗ K₂ d)` is `K₂ ⋙ m`. -/
noncomputable def chainRight : Prod.sectR (𝟙_ C) D ⋙ chain K₁ K₂ m ≅ K₂ ⋙ m :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (PrTensorLemmas.sectRCompProdCompTensorIso K₁ K₂) m

/-- The identification of the first leg is monoidal. -/
instance chainLeft_isMonoidal : NatTrans.IsMonoidal (chainLeft K₁ K₂ m).hom :=
  haveI := PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso K₁ K₂ (D := D) rfl fun _ _ => rfl
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (PrTensorLemmas.sectLCompProdCompTensorIso K₁ K₂).hom m))

/-- The identification of the second leg is monoidal. -/
instance chainRight_isMonoidal : NatTrans.IsMonoidal (chainRight K₁ K₂ m).hom :=
  haveI := PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso K₁ K₂ (C := C) rfl fun _ _ => rfl
  inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (PrTensorLemmas.sectRCompProdCompTensorIso K₁ K₂).hom m))

/-- The crossing of a central object through the first leg is the crossing of its image,
continued by the inverse braiding. -/
theorem crossesSquare_crossFirst (Z : Center C) {z : Q} (e : K₁.obj Z.1 ⟶ z) (p : C × D)
    (γ : z ⊗ K₁.obj p.1 ⟶ K₁.obj p.1 ⊗ z)
    (h : CrossesSquare e (𝟙 _) (conjMap K₁ (Z.2.β p.1).hom) γ) :
    CrossesSquare ((chainLeft K₁ K₂ m).hom.app Z.1 ≫ m.map e)
      (𝟙 ((chain K₁ K₂ m).obj p)) (crossFirst (chain K₁ K₂ m) Z p)
      (conjMap m (crossPair γ (β_ (K₂.obj p.2) z).inv)) := by
  have hu := conjMap_unit K₂ p.2
  rw [← braiding_tensorUnit_left (K₂.obj p.2)] at hu
  have h₁ : CrossesSquare (z := (K₁.obj Z.1, K₂.obj (𝟙_ D))) (z' := (z, 𝟙_ Q))
      (p := (K₁.obj p.1, K₂.obj p.2)) (p' := (K₁.obj p.1, K₂.obj p.2))
      (Prod.mkHom e (η K₂)) (𝟙 _)
      (conjMap (K₁.prod K₂) (z := (Z.1, 𝟙_ D)) (p := p)
        (Prod.mkHom (Z.2.β p.1).hom ((λ_ p.2).hom ≫ (ρ_ p.2).inv)))
      (Prod.mkHom γ (β_ (𝟙_ Q) (K₂.obj p.2)).hom) :=
    Prod.ext h hu
  have h₂ := ((h₁.map (tensor Q)).comp (by
    simpa using conjMap_tensor_left γ (K₂.obj p.2))).map m
  rw [← conjMap_comp (K₁.prod K₂) (tensor Q), ← conjMap_comp _ m] at h₂
  have he : m.map (((tensor Q).map (X := (K₁.obj Z.1, K₂.obj (𝟙_ D))) (Y := (z, 𝟙_ Q))
      (Prod.mkHom e (η K₂))) ≫ (ρ_ z).hom) =
      (chainLeft K₁ K₂ m).hom.app Z.1 ≫ m.map e := by
    simp [chainLeft, PrTensorLemmas.sectLCompProdCompTensorIso, tensorHom_def',
      whiskerLeftIso, Functor.Monoidal.εIso, Iso.trans_hom,
      -Functor.LaxMonoidal.right_unitality, ← Functor.map_comp]
    exact congrArg m.map (Category.assoc _ _ _).symm
  rw [← he]
  have hd : m.map ((tensor Q).map (𝟙 ((K₁.prod K₂).obj p)) ≫ 𝟙 _) =
      𝟙 ((chain K₁ K₂ m).obj p) := by simp
  rw [← hd]
  exact h₂

/-- The crossing of a central object through the second leg is the braiding past the first
image, continued by the crossing of its image. -/
theorem crossesSquare_crossSecond (Z : Center D) {z : Q} (e : K₂.obj Z.1 ⟶ z) (p : C × D)
    (γ : z ⊗ K₂.obj p.2 ⟶ K₂.obj p.2 ⊗ z)
    (h : CrossesSquare e (𝟙 _) (conjMap K₂ (Z.2.β p.2).hom) γ) :
    CrossesSquare ((chainRight K₁ K₂ m).hom.app Z.1 ≫ m.map e)
      (𝟙 ((chain K₁ K₂ m).obj p)) (crossSecond (chain K₁ K₂ m) Z p)
      (conjMap m (crossPair (β_ z (K₁.obj p.1)).hom γ)) := by
  have hu := conjMap_unit K₁ p.1
  rw [← braiding_tensorUnit_left (K₁.obj p.1)] at hu
  have h₁ : CrossesSquare (z := (K₁.obj (𝟙_ C), K₂.obj Z.1)) (z' := (𝟙_ Q, z))
      (p := (K₁.obj p.1, K₂.obj p.2)) (p' := (K₁.obj p.1, K₂.obj p.2))
      (Prod.mkHom (η K₁) e) (𝟙 _)
      (conjMap (K₁.prod K₂) (z := (𝟙_ C, Z.1)) (p := p)
        (Prod.mkHom ((λ_ p.1).hom ≫ (ρ_ p.1).inv) (Z.2.β p.2).hom))
      (Prod.mkHom (β_ (𝟙_ Q) (K₁.obj p.1)).hom γ) :=
    Prod.ext hu h
  have h₂ := ((h₁.map (tensor Q)).comp (by
    simpa using conjMap_tensor_right γ (K₁.obj p.1))).map m
  rw [← conjMap_comp (K₁.prod K₂) (tensor Q), ← conjMap_comp _ m] at h₂
  have he : m.map (((tensor Q).map (X := (K₁.obj (𝟙_ C), K₂.obj Z.1)) (Y := (𝟙_ Q, z))
      (Prod.mkHom (η K₁) e)) ≫ (λ_ z).hom) =
      (chainRight K₁ K₂ m).hom.app Z.1 ≫ m.map e := by
    simp [chainRight, PrTensorLemmas.sectRCompProdCompTensorIso, tensorHom_def,
      whiskerRightIso, Functor.Monoidal.εIso, Iso.trans_hom,
      -Functor.LaxMonoidal.left_unitality, ← Functor.map_comp]
    exact congrArg m.map (Category.assoc _ _ _).symm
  rw [← he]
  have hd : m.map ((tensor Q).map (𝟙 ((K₁.prod K₂).obj p)) ≫ 𝟙 _) =
      𝟙 ((chain K₁ K₂ m).obj p) := by simp
  rw [← hd]
  exact h₂

end Legs

section Transport

variable {k : Type u} [Field k]

/-- A crossing presented by a pair on pure objects, carried into `Q`, agrees with a natural
crossing of `Q` everywhere when it does so on pure objects. -/
theorem crossesSquare_pairIso {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
    {C C' I Q : TensCat k} (T : TensCat.Product C C' I) {G₁ : V ⥤ Center C.carrier}
    {G₂ : V ⥤ Center C'.carrier} {G : V ⥤ Center I.carrier} [G₁.Monoidal] [G₂.Monoidal]
    [G.Monoidal] (P : PairIso T.functor G₁ G₂ G) {K : I.carrier ⥤ Q.carrier} [K.Monoidal]
    (hK : IsCocontinuousLinear k K) {τ : C.carrier × C'.carrier ⥤ Q.carrier} [τ.Monoidal]
    (κ : T.functor ⋙ K ≅ τ) [NatTrans.IsMonoidal κ.hom] (v : V) {z₁ : C.carrier}
    {z₂ : C'.carrier} (ι₁ : (G₁.obj v).1 ⟶ z₁) (ι₂ : (G₂.obj v).1 ⟶ z₂)
    (f₁ : ∀ c, z₁ ⊗ c ⟶ c ⊗ z₁) (f₂ : ∀ c, z₂ ⊗ c ⟶ c ⊗ z₂)
    (h₁ : ∀ c, CrossesSquare ι₁ (𝟙 c) ((G₁.obj v).2.β c).hom (f₁ c))
    (h₂ : ∀ c, CrossesSquare ι₂ (𝟙 c) ((G₂.obj v).2.β c).hom (f₂ c))
    (γ : ∀ r : Q.carrier, τ.obj (z₁, z₂) ⊗ r ⟶ r ⊗ τ.obj (z₁, z₂))
    (hγ : ∀ {r r' : Q.carrier} (g : r ⟶ r'), CrossesSquare (𝟙 _) g (γ r) (γ r'))
    (hp : ∀ x : C.carrier × C'.carrier, conjMap τ (z := (z₁, z₂)) (p := x)
      (Prod.mkHom (f₁ x.1) (f₂ x.2)) = γ (τ.obj x))
    (i : I.carrier) :
    CrossesSquare (K.map (P.iso.inv.app v) ≫ κ.hom.app ((G₁.obj v).1, (G₂.obj v).1) ≫
        τ.map (Prod.mkHom ι₁ ι₂)) (𝟙 (K.obj i))
      (conjMap K ((G.obj v).2.β i).hom) (γ (K.obj i)) := by
  refine crossesSquare_ext T K hK _ _
    (fun g => crossesSquare_halfBraiding_natural (G.obj v) g) (fun r => γ (K.obj r))
    (fun g => hγ (K.map g)) (fun x => ?_) i
  have hP : CrossesSquare (P.iso.app v).hom (Iso.refl (T.functor.obj x)).hom
      (conjMap T.functor (z := ((G₁.obj v).1, (G₂.obj v).1)) (p := x)
        (Prod.mkHom ((G₁.obj v).2.β x.1).hom ((G₂.obj v).2.β x.2).hom))
      ((G.obj v).2.β (T.functor.obj x)).hom := by
    unfold CrossesSquare
    simp only [conjMap, Iso.refl_hom, id_tensorHom, tensorHom_id]
    exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).trans
      (P.halfBraiding v x.1 x.2).symm
  have e₁ : CrossesSquare (K.map (P.iso.app v).inv) (K.map (Iso.refl (T.functor.obj x)).inv)
      (conjMap K ((G.obj v).2.β (T.functor.obj x)).hom)
      (conjMap (T.functor ⋙ K) (z := ((G₁.obj v).1, (G₂.obj v).1)) (p := x)
        (Prod.mkHom ((G₁.obj v).2.β x.1).hom ((G₂.obj v).2.β x.2).hom)) := by
    rw [conjMap_comp]
    exact hP.symm.map K
  have e₂ := CrossesSquare.natTrans κ.hom (z := ((G₁.obj v).1, (G₂.obj v).1)) (p := x)
    (Prod.mkHom ((G₁.obj v).2.β x.1).hom ((G₂.obj v).2.β x.2).hom)
  have e₃ : CrossesSquare (z := ((G₁.obj v).1, (G₂.obj v).1)) (z' := (z₁, z₂))
      (p := x) (p' := x) (Prod.mkHom ι₁ ι₂) (𝟙 x)
      (Prod.mkHom ((G₁.obj v).2.β x.1).hom ((G₂.obj v).2.β x.2).hom)
      (Prod.mkHom (f₁ x.1) (f₂ x.2)) := Prod.ext (h₁ x.1) (h₂ x.2)
  have e₄ := e₃.map τ
  rw [hp] at e₄
  have e₅ : CrossesSquare (𝟙 (τ.obj (z₁, z₂))) (κ.inv.app x) (γ (τ.obj x))
      (γ (K.obj (T.functor.obj x))) := hγ _
  have := ((e₁.comp e₂).comp e₄).comp e₅
  refine (congrArg (fun t => CrossesSquare t (𝟙 _) _ _) (Category.assoc _ _ _).symm).mpr ?_
  simp at this ⊢
  exact this

end Transport

end BraidedDualizability.Chain
