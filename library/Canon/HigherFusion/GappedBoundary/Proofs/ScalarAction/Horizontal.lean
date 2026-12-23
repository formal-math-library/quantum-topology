/-
Products with an endomorphism of the unit along composition of 1-morphisms.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Vertical
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Composition

/-!
# Products along horizontal composition

A cell of the witnesses of composition over two elements has as first factor a cell of the
witnesses with vertices and ends in the value at `⟨0⟩`, whose composite is a conjugate of a side
when the other side comes from that value. Hence composing with a fixed cell along an object takes
a product of 3-morphisms with an endomorphism of the unit to such a product, on either side.

* `HigherFusion.isUnitMultiple_horizontal`: the composition.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace TensorCat BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Lifts

variable {n : ℕ} {A B A' B' U V U' V' : NUpleSimplicialSpace.{0} (n + 2)} {I : A ⟶ B} {R : B ⟶ A}
  {I' : A' ⟶ B'} {R' : B' ⟶ A'} {S : B ⟶ V} {S' : B' ⟶ V'} {Z : A ⟶ U} {Z' : A' ⟶ U'}
  {v : U ⟶ V} {v' : U' ⟶ V'} {d : A ⟶ A'} {D : B ⟶ B'} {a₀ : U ⟶ U'} {b₀ : V ⟶ V'}

/-- Maps of arrows followed by keeping the ends in a source are natural. -/
theorem homSpaceMapOfEq_comp_toRelHom_square (hv : v ≫ b₀ = a₀ ≫ v') {g : B ⟶ B'}
    (sS : S ≫ b₀ = g ≫ S') {x y : B.Obj} {x' y' : B'.Obj} {p q : U.Obj} {p' q' : U'.Obj}
    (hp : objMap a₀ p = p') (hq : objMap a₀ q = q') (hx : objMap S x = objMap v p)
    (hy : objMap S y = objMap v q) (gx : objMap g x = x') (gy : objMap g y = y')
    (kx : objMap S' x' = objMap v' p') (ky : objMap S' y' = objMap v' q') :
    (homSpaceMapOfEq S hx hy ≫ homSpaceToRelHom v p q) ≫ relHomMap a₀ b₀ hv =
      homSpaceMapOfEq g gx gy ≫ homSpaceMapOfEq S' kx ky ≫ homSpaceToRelHom v' p' q' := by
  subst hp hq
  refine ((Category.assoc _ _ _).trans (congrArg (homSpaceMapOfEq S hx hy ≫ ·)
    (homSpaceToRelHom_comp_relHomMap a₀ b₀ hv p q))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ homSpaceToRelHom v' _ _)
      (homSpaceMapOfEq_square sS hx hy gx gy _ _ kx ky)).trans (Category.assoc _ _ _))

/-- The images of arrows in a source are natural. -/
theorem sourceSide_comp_relHomMap (sZ : Z ≫ a₀ = d ≫ Z') (h : 𝟙 U ≫ a₀ = a₀ ≫ 𝟙 U') (a b : A.Obj) :
    sourceSide Z a b ≫ relHomMap a₀ a₀ h =
      homSpaceMapOfEq d rfl rfl ≫ sourceSide Z' (objMap d a) (objMap d b) :=
  homSpaceMapOfEq_comp_toRelHom_square h sZ (congrArg (fun g => objMap g a) sZ)
    (congrArg (fun g => objMap g b) sZ) rfl rfl rfl rfl rfl rfl

/-- The images of arrows among those with ends in a source are natural. -/
theorem targetSide_comp_relHomMap (h : I ≫ S = Z ≫ v) (h' : I' ≫ S' = Z' ≫ v')
    (hv : v ≫ b₀ = a₀ ≫ v') (sI : I ≫ D = d ≫ I') (sS : S ≫ b₀ = D ≫ S')
    (sZ : Z ≫ a₀ = d ≫ Z') (a b : A.Obj) :
    targetSide h a b ≫ relHomMap a₀ b₀ hv =
      homSpaceMapOfEq D (congrArg (fun g => objMap g a) sI) (congrArg (fun g => objMap g b) sI) ≫
        targetSide h' (objMap d a) (objMap d b) :=
  homSpaceMapOfEq_comp_toRelHom_square hv sS (congrArg (fun g => objMap g a) sZ)
    (congrArg (fun g => objMap g b) sZ) _ _ _ _ _ _

/-- Retractions on arrows between images are natural. -/
theorem retractSide_comp_homSpaceMapOfEq (hR : I ≫ R = 𝟙 A) (hR' : I' ≫ R' = 𝟙 A')
    (sI : I ≫ D = d ≫ I') (sR : R ≫ d = D ≫ R') (a b : A.Obj) :
    retractSide hR a b ≫ homSpaceMapOfEq d rfl rfl =
      homSpaceMapOfEq D (congrArg (fun g => objMap g a) sI) (congrArg (fun g => objMap g b) sI) ≫
        retractSide hR' (objMap d a) (objMap d b) :=
  homSpaceMapOfEq_square sR _ _ _ _ _ _ _ _

end Lifts

section Generic

variable {m : ℕ} {A₂ A₀ A₁ AW B₂ B₀ B₁ BW U V UW VW : NUpleSimplicialSpace.{0} (m + 2)}
  {d₂ : AW ⟶ A₂} {d₀ : AW ⟶ A₀} {d₁ : AW ⟶ A₁} {D₂ : BW ⟶ B₂} {D₀ : BW ⟶ B₀} {D₁ : BW ⟶ B₁}
  {I₂ : A₂ ⟶ B₂} {I₀ : A₀ ⟶ B₀} {I₁ : A₁ ⟶ B₁} {IW : AW ⟶ BW}
  {R₂ Q₂ : B₂ ⟶ A₂} {R₀ Q₀ : B₀ ⟶ A₀} {R₁ Q₁ : B₁ ⟶ A₁} {RW QW : BW ⟶ AW}
  {S₂ : B₂ ⟶ V} {S₀ : B₀ ⟶ V} {S₁ : B₁ ⟶ V} {SW : BW ⟶ VW}
  {Z₂ : A₂ ⟶ U} {Z₀ : A₀ ⟶ U} {Z₁ : A₁ ⟶ U} {ZW : AW ⟶ UW}
  {v : U ⟶ V} {vW : UW ⟶ VW} {τ₂ τ₀ τ₁ : VW ⟶ V} {ρ₂ ρ₀ ρ₁ : UW ⟶ U}

/-- A configuration of two levels in which the composite of a morphism over the upper source is a
conjugate of its first side carries products with a factor in the source to such products. -/
theorem exists_factor_lift (spA : IsPairSpan d₂ d₀) (spB : IsPairSpan D₂ D₀)
    (sI₂ : IW ≫ D₂ = d₂ ≫ I₂) (sI₀ : IW ≫ D₀ = d₀ ≫ I₀) (sI₁ : IW ≫ D₁ = d₁ ≫ I₁)
    (hR₂ : I₂ ≫ R₂ = 𝟙 _) (hR₀ : I₀ ≫ R₀ = 𝟙 _) (hR₁ : I₁ ≫ R₁ = 𝟙 _) (hRW : IW ≫ RW = 𝟙 _)
    (sR₂ : RW ≫ d₂ = D₂ ≫ R₂) (sR₀ : RW ≫ d₀ = D₀ ≫ R₀) (sR₁ : RW ≫ d₁ = D₁ ≫ R₁)
    (hQ₂ : I₂ ≫ Q₂ = 𝟙 _) (hQ₀ : I₀ ≫ Q₀ = 𝟙 _) (hQ₁ : I₁ ≫ Q₁ = 𝟙 _) (hQW : IW ≫ QW = 𝟙 _)
    (sQ₂ : QW ≫ d₂ = D₂ ≫ Q₂) (sQ₀ : QW ≫ d₀ = D₀ ≫ Q₀) (sQ₁ : QW ≫ d₁ = D₁ ≫ Q₁)
    (hS₂ : I₂ ≫ S₂ = Z₂ ≫ v) (hS₀ : I₀ ≫ S₀ = Z₀ ≫ v) (hS₁ : I₁ ≫ S₁ = Z₁ ≫ v)
    (hSW : IW ≫ SW = ZW ≫ vW) (sS₂ : SW ≫ τ₂ = D₂ ≫ S₂) (sS₀ : SW ≫ τ₀ = D₀ ≫ S₀)
    (sS₁ : SW ≫ τ₁ = D₁ ≫ S₁) (sZ₂ : ZW ≫ ρ₂ = d₂ ≫ Z₂) (sZ₀ : ZW ≫ ρ₀ = d₀ ≫ Z₀)
    (sZ₁ : ZW ≫ ρ₁ = d₁ ≫ Z₁) (hτ₂ : vW ≫ τ₂ = ρ₂ ≫ v) (hτ₀ : vW ≫ τ₀ = ρ₀ ≫ v)
    (hτ₁ : vW ≫ τ₁ = ρ₁ ≫ v)
    {W W' : AW.Obj} {a₂ b₂ : A₂.Obj} {a₀ b₀ : A₀.Obj} {a₁ b₁ : A₁.Obj}
    {J₂ : A₂.homSpace a₂ b₂ ⟶
      B₂.homSpace (objMap I₂ a₂) (objMap I₂ b₂)}
    (hJ₂ : J₂ = homSpaceMapOfEq I₂ rfl rfl)
    {J₁ : A₁.homSpace a₁ b₁ ⟶
      B₁.homSpace (objMap I₁ a₁) (objMap I₁ b₁)}
    (hJ₁ : J₁ = homSpaceMapOfEq I₁ rfl rfl)
    {P₂ N₂ : B₂.homSpace (objMap I₂ a₂) (objMap I₂ b₂) ⟶
      A₂.homSpace a₂ b₂}
    (hP₂ : P₂ = retractSide hR₂ _ _) (hN₂ : N₂ = retractSide hQ₂ _ _)
    {P₁ N₁ : B₁.homSpace (objMap I₁ a₁) (objMap I₁ b₁) ⟶
      A₁.homSpace a₁ b₁}
    (hP₁ : P₁ = retractSide hR₁ _ _) (hN₁ : N₁ = retractSide hQ₁ _ _)
    {F₂ : B₂.homSpace (objMap I₂ a₂) (objMap I₂ b₂) ⟶ relHom v}
    (hF₂ : F₂ = targetSide hS₂ _ _)
    {F₁ : B₁.homSpace (objMap I₁ a₁) (objMap I₁ b₁) ⟶ relHom v}
    (hF₁ : F₁ = targetSide hS₁ _ _)
    {E₂ : A₂.homSpace a₂ b₂ ⟶ relHom (𝟙 U)}
    (hE₂ : E₂ = sourceSide Z₂ _ _)
    {E₁ : A₁.homSpace a₁ b₁ ⟶ relHom (𝟙 U)}
    (hE₁ : E₁ = sourceSide Z₁ _ _)
    (h₁ : hoCat.map J₂ ⋙ hoCat.map P₂ = 𝟭 _) (h₂ : hoCat.map J₂ ⋙ hoCat.map N₂ = 𝟭 _)
    (h₃ : hoCat.map J₂ ⋙ hoCat.map F₂ = hoCat.map E₂ ⋙ hoCat.map (relHomMap (𝟙 U) v rfl))
    (k₁ : hoCat.map J₁ ⋙ hoCat.map P₁ = 𝟭 _) (k₂ : hoCat.map J₁ ⋙ hoCat.map N₁ = 𝟭 _)
    (k₃ : hoCat.map J₁ ⋙ hoCat.map F₁ = hoCat.map E₁ ⋙ hoCat.map (relHomMap (𝟙 U) v rfl))
    (hU : ∀ s t : hoCat (relHom (𝟙 U)), Subsingleton (s ⟶ t))
    (conj : ∀ {p q : hoCat (relHom (𝟙 UW))}
      (M : (hoCat.map (relHomMap (𝟙 UW) vW rfl)).obj p ⟶
        (hoCat.map (relHomMap (𝟙 UW) vW rfl)).obj q) (r : p ⟶ q) {A : hoCat (relHom v)}
      (φ : A ⟶ A) (i : (hoCat.map (relHomMap ρ₂ τ₂ hτ₂)).obj
        ((hoCat.map (relHomMap (𝟙 UW) vW rfl)).obj p) ≅ A),
      (hoCat.map (relHomMap ρ₂ τ₂ hτ₂)).map M = (i.hom ≫ φ ≫ i.inv) ≫
          (hoCat.map (relHomMap ρ₂ τ₂ hτ₂)).map ((hoCat.map (relHomMap (𝟙 UW) vW rfl)).map r) →
        (hoCat.map (relHomMap ρ₀ τ₀ hτ₀)).map M =
            (hoCat.map (relHomMap ρ₀ τ₀ hτ₀)).map
              ((hoCat.map (relHomMap (𝟙 UW) vW rfl)).map r) →
          ∃ i' : (hoCat.map (relHomMap ρ₁ τ₁ hτ₁)).obj
              ((hoCat.map (relHomMap (𝟙 UW) vW rfl)).obj p) ≅ A,
            (hoCat.map (relHomMap ρ₁ τ₁ hτ₁)).map M = (i'.hom ≫ φ ≫ i'.inv) ≫
              (hoCat.map (relHomMap ρ₁ τ₁ hτ₁)).map
                ((hoCat.map (relHomMap (𝟙 UW) vW rfl)).map r))
    (l₂ : objMap d₂ W = a₂) (l₂' : objMap d₂ W' = b₂) (l₀ : objMap d₀ W = a₀)
    (l₀' : objMap d₀ W' = b₀) (l₁ : objMap d₁ W = a₁) (l₁' : objMap d₁ W' = b₁)
    {p q : hoCat (AW.homSpace W W')} (w w' : p ⟶ q) {A : hoCat (relHom v)} (φ : A ⟶ A)
    (hw : (hoCat.map (homSpaceMapOfEq d₀ l₀ l₀')).map w =
      (hoCat.map (homSpaceMapOfEq d₀ l₀ l₀')).map w')
    (H : IsUnitFactor h₁ h₂ h₃ φ ((hoCat.map (homSpaceMapOfEq d₂ l₂ l₂')).map w)
      ((hoCat.map (homSpaceMapOfEq d₂ l₂ l₂')).map w')) :
    IsUnitFactor k₁ k₂ k₃ φ ((hoCat.map (homSpaceMapOfEq d₁ l₁ l₁')).map w)
      ((hoCat.map (homSpaceMapOfEq d₁ l₁ l₁')).map w') := by
  subst l₂ l₂' l₀ l₀' l₁ l₁'
  subst hJ₂ hJ₁ hP₂ hN₂ hP₁ hN₁ hF₂ hF₁ hE₂ hE₁
  have sq : ∀ {A B B' C : NUpleSimplicialSpace.{0} (m + 1)} {f : A ⟶ B} {g : B ⟶ C}
      {f' : A ⟶ B'} {g' : B' ⟶ C}, f ≫ g = f' ≫ g' →
      hoCat.map f ⋙ hoCat.map g = hoCat.map f' ⋙ hoCat.map g' := fun h =>
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_comp _ _))
  have ret : ∀ {A B : NUpleSimplicialSpace.{0} (m + 1)} {f : A ⟶ B} {g : B ⟶ A}, f ≫ g = 𝟙 A →
      hoCat.map f ⋙ hoCat.map g = 𝟭 _ := fun h =>
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_id _))
  have := (isPairSpan_homSpaceMapOfEq (a := objMap I₂ (objMap d₂ W))
    (a' := objMap I₂ (objMap d₂ W'))
    (b := objMap I₀ (objMap d₀ W)) (b' := objMap I₀ (objMap d₀ W')) spB
    (congrArg (fun g => objMap g W) sI₂)
    (congrArg (fun g => objMap g W') sI₂) (congrArg (fun g => objMap g W) sI₀)
    (congrArg (fun g => objMap g W') sI₀)).isEquivalence
  have := (isPairSpan_homSpaceMapOfEq (a := objMap d₂ W) (a' := objMap d₂ W') (b := objMap d₀ W)
    (b' := objMap d₀ W') spA rfl rfl rfl rfl).isEquivalence
  obtain ⟨t, ht, ht', ρ, i, hs⟩ := H
  exact exists_unitFactor_composite
    (UW := hoCat.map (relHomMap (𝟙 UW) vW rfl))
    (FW := hoCat.map (targetSide hSW W W')) (ZW := hoCat.map (sourceSide ZW W W'))
    (τ₂ := hoCat.map (relHomMap ρ₂ τ₂ hτ₂)) (τ₀ := hoCat.map (relHomMap ρ₀ τ₀ hτ₀))
    (τ₁ := hoCat.map (relHomMap ρ₁ τ₁ hτ₁))
    (ρ₂ := hoCat.map (relHomMap ρ₂ ρ₂ (by simp))) (ρ₀ := hoCat.map (relHomMap ρ₀ ρ₀ (by simp)))
    (ρ₁ := hoCat.map (relHomMap ρ₁ ρ₁ (by simp)))
    hU
    (sq (homSpaceMapOfEq_square sI₂ rfl rfl rfl rfl _ _ _ _))
    (sq (homSpaceMapOfEq_square sI₀ rfl rfl rfl rfl _ _ _ _))
    (sq (homSpaceMapOfEq_square sI₁ rfl rfl rfl rfl _ _ _ _))
    h₁ (ret (homSpaceMap_comp_retractSide hR₀ _ _)) k₁
    (ret (homSpaceMap_comp_retractSide hRW W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hRW hR₂ sI₂ sR₂ W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hRW hR₀ sI₀ sR₀ W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hRW hR₁ sI₁ sR₁ W W'))
    h₂ (ret (homSpaceMap_comp_retractSide hQ₀ _ _)) k₂
    (ret (homSpaceMap_comp_retractSide hQW W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hQW hQ₂ sI₂ sQ₂ W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hQW hQ₀ sI₀ sQ₀ W W'))
    (sq (retractSide_comp_homSpaceMapOfEq hQW hQ₁ sI₁ sQ₁ W W'))
    h₃ (sq (homSpaceMap_comp_targetSide hS₀ _ _)) k₃
    (sq (homSpaceMap_comp_targetSide hSW W W'))
    (sq (targetSide_comp_relHomMap hSW hS₂ hτ₂ sI₂ sS₂ sZ₂ W W'))
    (sq (targetSide_comp_relHomMap hSW hS₀ hτ₀ sI₀ sS₀ sZ₀ W W'))
    (sq (targetSide_comp_relHomMap hSW hS₁ hτ₁ sI₁ sS₁ sZ₁ W W'))
    (sq (sourceSide_comp_relHomMap sZ₂ (by simp) W W'))
    (sq (sourceSide_comp_relHomMap sZ₁ (by simp) W W'))
    (sq (relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) hτ₂))
    (sq (relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) hτ₀))
    (sq (relHomMap_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ (by simp) hτ₁))
    (sq (sourceSide_comp_relHomMap sZ₀ (by simp) W W'))
    (fun M r _ φ i g₂ g₀ => conj M r φ i g₂ g₀)
    w w' hw ht ht' hs

end Generic

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x y z : (C.obj (1 : ℕ)).Obj}
  {W W' : ((C.obj (1 : ℕ)).compSpace x y z).Obj}

-- Unifying the spaces of witnesses with the generic statement takes many heartbeats.
set_option maxHeartbeats 400000 in
/-- Composition along an object with a fixed cell on either side takes products to products. -/
theorem isUnitMultiple_horizontal (hC : IsSymmetricMonoidalComplete C)
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {g g' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {k k' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (hf : objMap ((C.obj (1 : ℕ)).compFirst x y z) W = f)
    (hf' : objMap ((C.obj (1 : ℕ)).compFirst x y z) W' = f')
    (hg : objMap ((C.obj (1 : ℕ)).compSecond x y z) W = g)
    (hg' : objMap ((C.obj (1 : ℕ)).compSecond x y z) W' = g')
    (hk : objMap ((C.obj (1 : ℕ)).compComposite x y z) W = k)
    (hk' : objMap ((C.obj (1 : ℕ)).compComposite x y z) W' = k')
    {P Q : hoCat (((C.obj (1 : ℕ)).compSpace x y z).homSpace W W')} (w w' : P ⟶ Q)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) :
    ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hg hg')).map w =
        (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hg hg')).map w' →
      IsUnitMultiple φ
        ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hf hf')).map w)
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hf hf')).map w') →
        IsUnitMultiple φ
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hk hk')).map w)
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hk hk')).map w')) ∧
    ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hf hf')).map w =
        (hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compFirst x y z) hf hf')).map w' →
      IsUnitMultiple φ
        ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hg hg')).map w)
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compSecond x y z) hg hg')).map w') →
        IsUnitMultiple φ
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hk hk')).map w)
          ((hoCat.map (homSpaceMapOfEq ((C.obj (1 : ℕ)).compComposite x y z) hk hk')).map w')) := by
  obtain ⟨e⟩ := nonempty_obj_zero hC
  have s0 := (hC.2 (0 : ℕ)).1
  have c0 := hC.1.isWeakEquivalence_toUnit_obj_zero
  have h₁ := map_inclSecond_comp C inclSecond_comp_segalMorphism_one
  have h₂ := map_inclSecond_comp C inclSecond_comp_foldMorphism
  have h₃ := map_inclSecond_comp_segalMorphism_zero C
  let ez := fun t : (C.obj (1 : ℕ)).Obj => congrArg (fun g => objMap g t) h₃
  let e₁ := fun t : (C.obj (1 : ℕ)).Obj => congrArg (fun g => objMap g t) h₁
  let e₂ := fun t : (C.obj (1 : ℕ)).Obj => congrArg (fun g => objMap g t) h₂
  have spY := isPairSpan_comp (hC.2 (2 : ℕ)) (objMap (C.map inclSecond) x)
    (objMap (C.map inclSecond) y) (objMap (C.map inclSecond) z)
  have spX := isPairSpan_comp (hC.2 (1 : ℕ)) x y z
  let IW := compSpaceMapTo (C.map inclSecond) (x := x) (y := y) (z := z) rfl rfl rfl
  let RW := compSpaceMapTo (C.map (SegalGamma.segalMorphism 2 1)) (e₁ x) (e₁ y) (e₁ z)
  let QW := compSpaceMapTo (C.map foldMorphism) (e₂ x) (e₂ y) (e₂ z)
  let FW := compSpaceMapTo (C.map (SegalGamma.segalMorphism 2 0)) (ez x) (ez y) (ez z) ≫
    compSpaceToRelWitness (C.map (SegalGamma.unitHom (1 : ℕ))) (objMap (C.map toZeroHom) x)
      (objMap (C.map toZeroHom) y) (objMap (C.map toZeroHom) z)
  let ZW := compSpaceMapTo (C.map toZeroHom) (x := x) (y := y) (z := z) rfl rfl rfl ≫
    compSpaceToRelWitness (𝟙 (C.obj (0 : ℕ))) (objMap (C.map toZeroHom) x)
      (objMap (C.map toZeroHom) y) (objMap (C.map toZeroHom) z)
  obtain ⟨iI₂, iI₀, iI₁⟩ := compSpaceMapTo_comp_sides (C.map inclSecond) (x := x) (y := y)
    (z := z) rfl rfl rfl
  obtain ⟨iR₂, iR₀, iR₁⟩ := compSpaceMapTo_comp_sides
    (C.map (SegalGamma.segalMorphism 2 1)) (e₁ x) (e₁ y) (e₁ z)
  obtain ⟨iQ₂, iQ₀, iQ₁⟩ := compSpaceMapTo_comp_sides (C.map foldMorphism) (e₂ x) (e₂ y) (e₂ z)
  obtain ⟨iS₂, iS₀, iS₁⟩ := compSpaceMapTo_comp_sides
    (C.map (SegalGamma.segalMorphism 2 0)) (ez x) (ez y) (ez z)
  obtain ⟨iZ₂, iZ₀, iZ₁⟩ := compSpaceMapTo_comp_sides (C.map toZeroHom) (x := x) (y := y)
    (z := z) rfl rfl rfl
  obtain ⟨τ₂, τ₀, τ₁⟩ := compSpaceToRelWitness_comp_side (C.map (SegalGamma.unitHom (1 : ℕ)))
    (objMap (C.map toZeroHom) x) (objMap (C.map toZeroHom) y) (objMap (C.map toZeroHom) z)
  obtain ⟨π₂, π₀, π₁⟩ := compSpaceToRelWitness_comp_side (𝟙 (C.obj (0 : ℕ)))
    (objMap (C.map toZeroHom) x)
    (objMap (C.map toZeroHom) y) (objMap (C.map toZeroHom) z)
  have hWR : IW ≫ RW = 𝟙 _ := (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans
    (compSpaceMapTo_eq_id h₁ _ _ _)
  have hWQ : IW ≫ QW = 𝟙 _ := (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans
    (compSpaceMapTo_eq_id h₂ _ _ _)
  have hWF : IW ≫ FW = ZW ≫ endsWitness (C.map (SegalGamma.unitHom (1 : ℕ))) := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
      ((Category.assoc _ _ _).trans ((congrArg
        (compSpaceMapTo (C.map toZeroHom) (x := x) (y := y) (z := z) rfl rfl rfl ≫ ·)
          (compSpaceMapTo_comp_toRelWitness (𝟙 _) (C.map (SegalGamma.unitHom (1 : ℕ))) rfl
            (objMap (C.map toZeroHom) x) (objMap (C.map toZeroHom) y)
            (objMap (C.map toZeroHom) z))).trans (Category.assoc _ _ _).symm))
    exact (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans ((compSpaceMapTo_congr _ _ _ _ h₃).trans
      (compSpaceMapTo_comp _ _ _ _ _ _ _ _).symm)
  have side : ∀ {A B A' T T' T'' : NUpleSimplicialSpace.{0} 2} {f : A ⟶ B} {g : B ⟶ T}
      {k : T ⟶ T'}
      {k' : B ⟶ T''} {m : A ⟶ A'} {m' : A' ⟶ T''} {l : T'' ⟶ T'}, g ≫ k = k' ≫ l →
      f ≫ k' = m ≫ m' → (f ≫ g) ≫ k = m ≫ m' ≫ l := fun hg hf => by
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
  have tF₂ := side τ₂ iS₂
  have tF₀ := side τ₀ iS₀
  have tF₁ := side τ₁ iS₁
  have tZ₂ := side π₂ iZ₂
  have tZ₀ := side π₀ iZ₀
  have tZ₁ := side π₁ iZ₁
  have hR : ∀ p q : (C.obj (1 : ℕ)).Obj,
      homSpaceMap (C.map inclSecond) p q ≫ homSpaceMapOfEq _ (e₁ p) (e₁ q) = 𝟙 _ :=
    fun p q => homSpaceMap_comp_retractSide h₁ p q
  have hQ : ∀ p q : (C.obj (1 : ℕ)).Obj,
      homSpaceMap (C.map inclSecond) p q ≫ homSpaceMapOfEq _ (e₂ p) (e₂ q) = 𝟙 _ :=
    fun p q => homSpaceMap_comp_retractSide h₂ p q
  refine ⟨?_, ?_⟩
  · have key := exists_factor_lift (m := 0) (I₂ := homSpaceMap (C.map inclSecond) x y)
      (I₀ := homSpaceMap (C.map inclSecond) y z) (I₁ := homSpaceMap (C.map inclSecond) x z)
      (v := endsRel (C.map (SegalGamma.unitHom (1 : ℕ))))
      (vW := endsWitness (C.map (SegalGamma.unitHom (1 : ℕ)))) spX spY iI₂ iI₀ iI₁
      (hR x y) (hR y z) (hR x z) hWR iR₂ iR₀ iR₁
      (hQ x y) (hQ y z) (hQ x z) hWQ iQ₂ iQ₀ iQ₁
      (homSpaceMap_comp_sideArrow h₃ x y) (homSpaceMap_comp_sideArrow h₃ y z)
      (homSpaceMap_comp_sideArrow h₃ x z) hWF tF₂ tF₀ tF₁ tZ₂ tZ₀ tZ₁
      (relWitnessMap_comp_first _ _ _) (relWitnessMap_comp_second _ _ _)
      (relWitnessMap_comp_composite _ _ _)
      (W := W) (W' := W') (a₀ := g) (b₀ := g')
      (J₂ := twoHomImage (C.map inclSecond) f f') (twoHomImage_eq _ f f')
      (J₁ := twoHomImage (C.map inclSecond) k k') (twoHomImage_eq _ k k')
      (P₂ := twoHomRetract h₁) (N₂ := twoHomRetract h₂)
      (twoHomRetract_eq h₁ _ _ _) (twoHomRetract_eq h₂ _ _ _)
      (P₁ := twoHomRetract h₁) (N₁ := twoHomRetract h₂)
      (twoHomRetract_eq h₁ _ _ _) (twoHomRetract_eq h₂ _ _ _)
      (F₂ := sideFactor h₃) (sideFactor_eq_targetSide h₃ f f')
      (F₁ := sideFactor h₃) (sideFactor_eq_targetSide h₃ k k')
      (E₂ := zeroFactor (C.map toZeroHom) f f') (zeroFactor_eq_sourceSide _ f f')
      (E₁ := zeroFactor (C.map toZeroHom) k k') (zeroFactor_eq_sourceSide _ k k')
    dsimp only [Nat.reduceAdd] at key
    exact key (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
      (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp
      (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
      (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp (p := P) (q := Q)
      (subsingleton_hom_closedTwoZero s0 c0)
      (fun M r _ φ i g₂ g₀ => exists_conjugate_closedWitness _ s0 c0
        (hC.2 (1 : ℕ)) e M r φ i g₂ g₀)
      hf hf' hg hg' hk hk' w w' φ
  · have key := exists_factor_lift (m := 0) (I₂ := homSpaceMap (C.map inclSecond) y z)
      (I₀ := homSpaceMap (C.map inclSecond) x y) (I₁ := homSpaceMap (C.map inclSecond) x z)
      (v := endsRel (C.map (SegalGamma.unitHom (1 : ℕ))))
      (vW := endsWitness (C.map (SegalGamma.unitHom (1 : ℕ)))) spX.symm spY.symm iI₀ iI₂ iI₁
      (hR y z) (hR x y) (hR x z) hWR iR₀ iR₂ iR₁
      (hQ y z) (hQ x y) (hQ x z) hWQ iQ₀ iQ₂ iQ₁
      (homSpaceMap_comp_sideArrow h₃ y z) (homSpaceMap_comp_sideArrow h₃ x y)
      (homSpaceMap_comp_sideArrow h₃ x z) hWF tF₀ tF₂ tF₁ tZ₀ tZ₂ tZ₁
      (relWitnessMap_comp_second _ _ _) (relWitnessMap_comp_first _ _ _)
      (relWitnessMap_comp_composite _ _ _)
      (W := W) (W' := W') (a₀ := f) (b₀ := f')
      (J₂ := twoHomImage (C.map inclSecond) g g') (twoHomImage_eq _ g g')
      (J₁ := twoHomImage (C.map inclSecond) k k') (twoHomImage_eq _ k k')
      (P₂ := twoHomRetract h₁) (N₂ := twoHomRetract h₂)
      (twoHomRetract_eq h₁ _ _ _) (twoHomRetract_eq h₂ _ _ _)
      (P₁ := twoHomRetract h₁) (N₁ := twoHomRetract h₂)
      (twoHomRetract_eq h₁ _ _ _) (twoHomRetract_eq h₂ _ _ _)
      (F₂ := sideFactor h₃) (sideFactor_eq_targetSide h₃ g g')
      (F₁ := sideFactor h₃) (sideFactor_eq_targetSide h₃ k k')
      (E₂ := zeroFactor (C.map toZeroHom) g g') (zeroFactor_eq_sourceSide _ g g')
      (E₁ := zeroFactor (C.map toZeroHom) k k') (zeroFactor_eq_sourceSide _ k k')
    dsimp only [Nat.reduceAdd] at key
    exact key (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
      (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp
      (hoCat_retract_comp inclSecond_comp_segalMorphism_one)
      (hoCat_retract_comp inclSecond_comp_foldMorphism) hoCat_side_comp (p := P) (q := Q)
      (subsingleton_hom_closedTwoZero s0 c0)
      (fun M r _ φ i g₂ g₀ => exists_conjugate_closedWitness_second _ s0 c0
        (hC.2 (1 : ℕ)) e M r φ i g₂ g₀)
      hg hg' hf hf' hk hk' w w' φ

end HigherFusion
