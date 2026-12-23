/-
Associators of identity defects and tensor products.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorTensor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.IdentityBraided

/-!
# Associators with an identity and tensor products

Where one of three composable defects is an identity defect, the comparisons of composition with
identities turn the compatibility of the associator with tensor products into one between
comparisons of pairs.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_leftPair`,
  `FieldTheoryResults.ConformalNets.Operations.compAssocIso_rightPair`: an identity on either side.
* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_middlePair`: an identity in the middle.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open DefectObj (tensor tensorMap)

namespace Operations

variable (O : Operations) {X X' X'' Y Y' Y'' : DefectObj}

/-- Composites of composites of morphisms, named by their two components. -/
theorem compMap_comp_eq {e : X.tgt = Y.src} {e' : X'.tgt = Y'.src} {e'' : X''.tgt = Y''.src}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} {h : X ⟶ X''} {k : Y ⟶ Y''}
    (hf : f ≫ f' = h) (hg : g ≫ g' = k) (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e'' = eqToHom e' ≫ g'.src)
    (w'' : h.tgt ≫ eqToHom e'' = eqToHom e ≫ k.src) :
    O.compMap e e' f g w ≫ O.compMap e' e'' f' g' w' = O.compMap e e'' h k w'' := by
  subst hf hg
  exact (O.compMap_comp e e' e'' f g f' g' w w' w'').symm

/-- **The associator with an identity on the left** respects the comparisons of composites with
identities and tensor products. -/
theorem compAssocIso_leftPair (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    {μ : tensor (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj X') ⟶
      O.leftPairFunctor.obj (tensor X X')} (hμ : O.IsLeftPairComparison μ)
    {ν : tensor (O.leftPairFunctor.obj (O.compObj X Y e))
        (O.leftPairFunctor.obj (O.compObj X' Y' e')) ⟶
      O.leftPairFunctor.obj (tensor (O.compObj X Y e) (O.compObj X' Y' e'))}
    (hν : O.IsLeftPairComparison ν)
    (w : μ.tgt ≫ eqToHom (tensor_composable e e') =
      eqToHom (tensor_composable e e') ≫ DefectHom.src (𝟙 (tensor Y Y'))) :
    O.splitTensor (X := O.leftPairFunctor.obj X) (X' := O.leftPairFunctor.obj X') e e' ≫
        tensorMap (O.compAssocIso (identityFunctor.obj X.src) X Y rfl e).hom
          (O.compAssocIso (identityFunctor.obj X'.src) X' Y' rfl e').hom ≫ ν =
      O.compMap (X := tensor (O.leftPairFunctor.obj X) (O.leftPairFunctor.obj X'))
          (X' := O.leftPairFunctor.obj (tensor X X')) (Y := tensor Y Y') (Y' := tensor Y Y')
          (tensor_composable e e') (tensor_composable e e') μ (𝟙 _) w ≫
        (O.compAssocIso (identityFunctor.obj (X.src.tensor X'.src)) (tensor X X') (tensor Y Y') rfl
          (tensor_composable e e')).hom ≫
        O.leftPairFunctor.map (O.splitTensor e e') := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, N, E⟩ := Y
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', N', E'⟩ := Y'
  cases e
  cases e'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let a := identityFunctor.obj A
  let a' := identityFunctor.obj A'
  let XT := tensor Xo Xo'
  let YT := tensor Yo Yo'
  let c := identityComparison A A'
  let P := O.leftPairFunctor.obj
  let XY := O.compObj Xo Yo rfl
  let XY' := O.compObj Xo' Yo' rfl
  let Z := O.compObj XT YT rfl
  let i := identityFunctor.obj (A.tensor A')
  let s := O.splitTensor (X := Xo) (Y := Yo) (X' := Xo') (Y' := Yo') rfl rfl
  let s₀ := O.splitTensor (X := a) (Y := Xo) (X' := a') (Y' := Xo') rfl rfl
  let s₁ := O.splitTensor (X := P Xo) (Y := Yo) (X' := P Xo') (Y' := Yo') rfl rfl
  let s₂ := O.splitTensor (X := a) (Y := XY) (X' := a') (Y' := XY') rfl rfl
  let t := tensorMap (O.compAssocIso a Xo Yo rfl rfl).hom (O.compAssocIso a' Xo' Yo' rfl rfl).hom
  let αT := (O.compAssocIso i XT YT rfl rfl).hom
  let a₀ := (O.compAssocIso (tensor a a') XT YT rfl rfl).hom
  have h₀ : DefectHom.tgt s₀ = NetIso.id _ := O.splitTensor_tgt rfl rfl
  have hs : DefectHom.src s = NetIso.id _ := O.splitTensor_src rfl rfl
  have hc : DefectHom.tgt c = NetIso.id _ := tgt_identityComparison A A'
  let q := O.compMap (X := O.compObj (tensor a a') XT rfl) (X' := tensor (P Xo) (P Xo')) (Y := YT)
    (Y' := YT) rfl rfl s₀ (𝟙 YT) (comp_eqToHom_of_id h₀ rfl)
  let r := O.compMap (X := tensor a a') (X' := tensor a a') (Y := Z) (Y' := tensor XY XY')
    rfl rfl (𝟙 _) s (comp_eqToHom_of_id rfl hs)
  let u := O.compMap (X := tensor (P Xo) (P Xo')) (X' := P XT) (Y := YT) (Y' := YT) rfl rfl μ
    (𝟙 YT) w
  let m := O.compMap (X := i) (X' := i) (Y := Z) (Y' := tensor XY XY') rfl rfl (𝟙 i) s
    (comp_eqToHom_of_id rfl hs)
  let cν := O.compMap (X := tensor a a') (X' := i) (Y := tensor XY XY') (Y' := tensor XY XY')
    rfl rfl c (𝟙 _) (comp_eqToHom_of_id hc rfl)
  let cd := O.compMap (X := tensor a a') (X' := i) (Y := XT) (Y' := XT) rfl rfl c (𝟙 XT)
    (comp_eqToHom_of_id hc rfl)
  let d := O.compMap (X := tensor a a') (X' := i) (Y := Z) (Y' := Z) rfl rfl c (𝟙 Z)
    (comp_eqToHom_of_id hc rfl)
  let cc := O.compMap (X := O.compObj (tensor a a') XT rfl) (X' := O.compObj i XT rfl) (Y := YT)
    (Y' := YT) rfl rfl cd (𝟙 YT) rfl
  let k := O.compMap (X := tensor a a') (X' := i) (Y := Z) (Y' := tensor XY XY') rfl rfl c s
    (comp_eqToHom_of_id hc hs)
  have h : a₀ ≫ r ≫ s₂ = q ≫ s₁ ≫ t :=
    O.compAssocIso_tensor (X := a) (Y := Xo) (Z := Yo) (X' := a') (Y' := Xo') (Z' := Yo')
      rfl rfl rfl rfl (comp_eqToHom_of_id rfl hs) (comp_eqToHom_of_id h₀ rfl)
  have hP : O.leftPairFunctor.map s = m :=
    O.compMap_congr ((congrArg identityFunctor.map hs).trans (identityFunctor.map_id _)) rfl _ _
  have h₁ : r ≫ cν = k := O.compMap_comp_eq (Category.id_comp _) (Category.comp_id _) _ _ _
  have h₂ : d ≫ m = k := O.compMap_comp_eq (Category.comp_id _) (Category.id_comp _) _ _ _
  have h₃ : q ≫ u = cc := O.compMap_comp_eq hμ (Category.id_comp _) _ _ _
  have h₄ : cc ≫ αT = a₀ ≫ d :=
    (O.compAssocIso_natural (X := tensor a a') (Y := XT) (Z := YT) (X' := i) (Y' := XT)
      (Z' := YT) rfl rfl rfl rfl c (𝟙 XT) (𝟙 YT) (comp_eqToHom_of_id hc rfl) rfl).trans
      (congrArg (a₀ ≫ ·) (O.compMap_congr rfl (O.compMap_id rfl rfl) _ _))
  have : IsIso q := IsGroupoid.all_isIso q
  have hl : q ≫ s₁ ≫ t ≫ ν = a₀ ≫ k :=
    (((Category.assoc _ _ _).trans (congrArg (q ≫ ·) (Category.assoc _ _ _))).symm.trans
      (congrArg (· ≫ ν) h.symm)).trans ((Category.assoc _ _ _).trans (congrArg (a₀ ≫ ·)
        ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hν).trans h₁))))
  have gen : ∀ {p₁ p₂ p₃ p₄ p₅ p₆ : DefectObj} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (g' : p₃ ⟶ p₅)
      (n : p₅ ⟶ p₆) (fg : p₁ ⟶ p₃) (o : p₁ ⟶ p₄) (o' : p₄ ⟶ p₅) (on : p₄ ⟶ p₆),
      f ≫ g = fg → fg ≫ g' = o ≫ o' → o' ≫ n = on → f ≫ g ≫ g' ≫ n = o ≫ on := by
    intro _ _ _ _ _ _ f g g' n fg o o' on e₁ e₂ e₃
    rw [reassoc_of% e₁, reassoc_of% e₂, e₃]
  have hr : q ≫ u ≫ αT ≫ m = a₀ ≫ k := gen q u αT m cc a₀ d k h₃ h₄ h₂
  have key : s₁ ≫ t ≫ ν = u ≫ αT ≫ m := (cancel_epi q).1 (hl.trans hr.symm)
  exact key.trans (congrArg (fun x => u ≫ αT ≫ x) hP).symm

/-- **The associator with an identity on the right** respects the comparisons of composites with
identities and tensor products. -/
theorem compAssocIso_rightPair (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    {μ : tensor (O.rightPairFunctor.obj Y) (O.rightPairFunctor.obj Y') ⟶
      O.rightPairFunctor.obj (tensor Y Y')} (hμ : O.IsRightPairComparison μ)
    {ν : tensor (O.rightPairFunctor.obj (O.compObj X Y e))
        (O.rightPairFunctor.obj (O.compObj X' Y' e')) ⟶
      O.rightPairFunctor.obj (tensor (O.compObj X Y e) (O.compObj X' Y' e'))}
    (hν : O.IsRightPairComparison ν)
    (w : DefectHom.tgt (𝟙 (tensor X X')) ≫ eqToHom (tensor_composable e e') =
      eqToHom (tensor_composable e e') ≫ μ.src) :
    O.splitTensor (Y := O.rightPairFunctor.obj Y) (Y' := O.rightPairFunctor.obj Y') e e' ≫
        tensorMap (O.compAssocIso X Y (identityFunctor.obj Y.tgt) e rfl).inv
          (O.compAssocIso X' Y' (identityFunctor.obj Y'.tgt) e' rfl).inv ≫ ν =
      O.compMap (X := tensor X X') (X' := tensor X X')
          (Y := tensor (O.rightPairFunctor.obj Y) (O.rightPairFunctor.obj Y'))
          (Y' := O.rightPairFunctor.obj (tensor Y Y'))
          (tensor_composable e e') (tensor_composable e e') (𝟙 _) μ w ≫
        (O.compAssocIso (tensor X X') (tensor Y Y') (identityFunctor.obj (Y.tgt.tensor Y'.tgt))
          (tensor_composable e e') rfl).inv ≫
        O.rightPairFunctor.map (O.splitTensor e e') := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, N, E⟩ := Y
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', N', E'⟩ := Y'
  cases e
  cases e'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let a := identityFunctor.obj N
  let a' := identityFunctor.obj N'
  let XT := tensor Xo Xo'
  let YT := tensor Yo Yo'
  let c := identityComparison N N'
  let P := O.rightPairFunctor.obj
  let XY := O.compObj Xo Yo rfl
  let XY' := O.compObj Xo' Yo' rfl
  let Z := O.compObj XT YT rfl
  let i := identityFunctor.obj (N.tensor N')
  let s := O.splitTensor (X := Xo) (Y := Yo) (X' := Xo') (Y' := Yo') rfl rfl
  let s₀ := O.splitTensor (X := Yo) (Y := a) (X' := Yo') (Y' := a') rfl rfl
  let s₁ := O.splitTensor (X := XY) (Y := a) (X' := XY') (Y' := a') rfl rfl
  let s₂ := O.splitTensor (X := Xo) (Y := P Yo) (X' := Xo') (Y' := P Yo') rfl rfl
  let α := O.compAssocIso Xo Yo a rfl rfl
  let α' := O.compAssocIso Xo' Yo' a' rfl rfl
  let αT := O.compAssocIso XT YT i rfl rfl
  let a₀ := O.compAssocIso XT YT (tensor a a') rfl rfl
  have hs : DefectHom.tgt s = NetIso.id _ := O.splitTensor_tgt rfl rfl
  have h₀ : DefectHom.src s₀ = NetIso.id _ := O.splitTensor_src rfl rfl
  have hc : DefectHom.src c = NetIso.id _ := src_identityComparison N N'
  let q := O.compMap (X := Z) (X' := tensor XY XY') (Y := tensor a a') (Y' := tensor a a')
    rfl rfl s (𝟙 _) (comp_eqToHom_of_id hs rfl)
  let r := O.compMap (X := XT) (X' := XT) (Y := O.compObj YT (tensor a a') rfl)
    (Y' := tensor (P Yo) (P Yo')) rfl rfl (𝟙 XT) s₀ (comp_eqToHom_of_id rfl h₀)
  let u := O.compMap (X := XT) (X' := XT) (Y := tensor (P Yo) (P Yo')) (Y' := P YT) rfl rfl (𝟙 XT)
    μ w
  let m := O.compMap (X := Z) (X' := tensor XY XY') (Y := i) (Y' := i) rfl rfl s (𝟙 i)
    (comp_eqToHom_of_id hs rfl)
  let cν := O.compMap (X := tensor XY XY') (X' := tensor XY XY') (Y := tensor a a') (Y' := i)
    rfl rfl (𝟙 _) c (comp_eqToHom_of_id rfl hc)
  let cd := O.compMap (X := YT) (X' := YT) (Y := tensor a a') (Y' := i) rfl rfl (𝟙 YT) c
    (comp_eqToHom_of_id rfl hc)
  let d := O.compMap (X := Z) (X' := Z) (Y := tensor a a') (Y' := i) rfl rfl (𝟙 Z) c
    (comp_eqToHom_of_id rfl hc)
  let cc := O.compMap (X := XT) (X' := XT) (Y := O.compObj YT (tensor a a') rfl)
    (Y' := O.compObj YT i rfl) rfl rfl (𝟙 XT) cd rfl
  let k := O.compMap (X := Z) (X' := tensor XY XY') (Y := tensor a a') (Y' := i) rfl rfl s c
    (comp_eqToHom_of_id hs hc)
  have h : a₀.hom ≫ r ≫ s₂ = q ≫ s₁ ≫ tensorMap α.hom α'.hom :=
    O.compAssocIso_tensor (X := Xo) (Y := Yo) (Z := a) (X' := Xo') (Y' := Yo') (Z' := a')
      rfl rfl rfl rfl (comp_eqToHom_of_id rfl h₀) (comp_eqToHom_of_id hs rfl)
  have hP : O.rightPairFunctor.map s = m :=
    O.compMap_congr rfl ((congrArg identityFunctor.map hs).trans (identityFunctor.map_id _)) _ _
  have h₁ : q ≫ cν = k := O.compMap_comp_eq (Category.comp_id _) (Category.id_comp _) _ _ _
  have h₂ : d ≫ m = k := O.compMap_comp_eq (Category.id_comp _) (Category.comp_id _) _ _ _
  have h₃ : r ≫ u = cc := O.compMap_comp_eq (Category.id_comp _) hμ _ _ _
  have h₄ : d ≫ αT.hom = a₀.hom ≫ cc :=
    (congrArg (· ≫ αT.hom) (O.compMap_congr (O.compMap_id rfl rfl).symm rfl _ _)).trans
      (O.compAssocIso_natural (X := XT) (Y := YT) (Z := tensor a a') (X' := XT) (Y' := YT)
        (Z' := i) rfl rfl rfl rfl (𝟙 XT) (𝟙 YT) c rfl (comp_eqToHom_of_id rfl hc))
  have ht : tensorMap α.hom α'.hom ≫ tensorMap α.inv α'.inv = 𝟙 _ :=
    (DefectObj.tensorMap_comp _ _ _ _).trans
      ((congrArg₂ tensorMap α.hom_inv_id α'.hom_inv_id).trans (DefectObj.tensorMap_id _ _))
  have gen : ∀ {p₁ p₂ p₃ p₄ p₅ p₆ : DefectObj} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (t : p₃ ⟶ p₄)
      (t' : p₄ ⟶ p₃) (n : p₃ ⟶ p₆) (x : p₁ ⟶ p₅) (y : p₅ ⟶ p₄) (cn : p₂ ⟶ p₆) (on : p₁ ⟶ p₆),
      x ≫ y = f ≫ g ≫ t → t ≫ t' = 𝟙 p₃ → g ≫ n = cn → f ≫ cn = on →
        x ≫ y ≫ t' ≫ n = on := by
    intro _ _ _ _ _ _ f g t t' n x y cn on e₁ e₂ e₃ e₄
    rw [reassoc_of% e₁, reassoc_of% e₂, e₃, e₄]
  have hl : a₀.hom ≫ r ≫ s₂ ≫ tensorMap α.inv α'.inv ≫ ν = k :=
    (congrArg (a₀.hom ≫ ·) (Category.assoc _ _ _).symm).trans
      (gen q s₁ (tensorMap α.hom α'.hom) (tensorMap α.inv α'.inv) ν a₀.hom (r ≫ s₂) cν k
        h ht hν h₁)
  have gen' : ∀ {p₁ p₂ p₃ p₄ p₅ p₆ : DefectObj} (x : p₁ ⟶ p₂) (g : p₂ ⟶ p₄) (g' : p₄ ⟶ p₅)
      (αi : p₃ ≅ p₅) (n : p₃ ⟶ p₆) (cg : p₂ ⟶ p₅) (o : p₁ ⟶ p₃) (on : p₁ ⟶ p₆),
      g ≫ g' = cg → o ≫ αi.hom = x ≫ cg → o ≫ n = on →
        x ≫ g ≫ g' ≫ αi.inv ≫ n = on := by
    intro _ _ _ _ _ _ x g g' αi n cg o on e₁ e₂ e₃
    rw [reassoc_of% e₁, ← reassoc_of% e₂, Iso.hom_inv_id_assoc, e₃]
  have hr : a₀.hom ≫ r ≫ u ≫ αT.inv ≫ m = k := gen' a₀.hom r u αT m cc d k h₃ h₄ h₂
  have : IsIso r := IsGroupoid.all_isIso r
  have key : s₂ ≫ tensorMap α.inv α'.inv ≫ ν = u ≫ αT.inv ≫ m :=
    (cancel_epi r).1 ((cancel_epi a₀.hom).1 (hl.trans hr.symm))
  exact key.trans (congrArg (fun x => u ≫ αT.inv ≫ x) hP).symm

/-- **The associator with an identity in the middle** respects the comparisons of composites with
identities and tensor products: a morphism that the comparison on the second side carries to the
associator after that on the first splits into the two associators. -/
theorem compAssocIso_middlePair {A B N A' B' N' : FiniteNet} (D : Defect A B) (E : Defect B N)
    (D' : Defect A' B') (E' : Defect B' N') :
    letI Xo : DefectObj := ⟨A, B, D⟩
    letI Yo : DefectObj := ⟨B, N, E⟩
    letI Xo' : DefectObj := ⟨A', B', D'⟩
    letI Yo' : DefectObj := ⟨B', N', E'⟩
    ∀ {μ : tensor (O.rightPairFunctor.obj Xo) (O.rightPairFunctor.obj Xo') ⟶
        O.rightPairFunctor.obj (tensor Xo Xo')} (_hμ : O.IsRightPairComparison μ)
      {ν : tensor (O.leftPairFunctor.obj Yo) (O.leftPairFunctor.obj Yo') ⟶
        O.leftPairFunctor.obj (tensor Yo Yo')} (_hν : O.IsLeftPairComparison ν)
      (w : μ.tgt ≫
          eqToHom (rfl : (O.rightPairFunctor.obj (tensor Xo Xo')).tgt = (tensor Yo Yo').src) =
        eqToHom (rfl : (tensor (O.rightPairFunctor.obj Xo) (O.rightPairFunctor.obj Xo')).tgt =
          (tensor Yo Yo').src) ≫ DefectHom.src (𝟙 (tensor Yo Yo')))
      (w' : DefectHom.tgt (𝟙 (tensor Xo Xo')) ≫
          eqToHom (rfl : (tensor Xo Xo').tgt = (O.leftPairFunctor.obj (tensor Yo Yo')).src) =
        eqToHom (rfl : (tensor Xo Xo').tgt =
          (tensor (O.leftPairFunctor.obj Yo) (O.leftPairFunctor.obj Yo')).src) ≫ ν.src)
      (φ : O.compObj (tensor (O.rightPairFunctor.obj Xo) (O.rightPairFunctor.obj Xo'))
          (tensor Yo Yo') rfl ⟶
        O.compObj (tensor Xo Xo') (tensor (O.leftPairFunctor.obj Yo) (O.leftPairFunctor.obj Yo'))
          rfl),
      φ ≫ O.compMap (X := tensor Xo Xo') (X' := tensor Xo Xo')
            (Y := tensor (O.leftPairFunctor.obj Yo) (O.leftPairFunctor.obj Yo'))
            (Y' := O.leftPairFunctor.obj (tensor Yo Yo')) rfl rfl (𝟙 (tensor Xo Xo')) ν w' =
        O.compMap (X := tensor (O.rightPairFunctor.obj Xo) (O.rightPairFunctor.obj Xo'))
            (X' := O.rightPairFunctor.obj (tensor Xo Xo')) (Y := tensor Yo Yo')
            (Y' := tensor Yo Yo') rfl rfl μ (𝟙 (tensor Yo Yo')) w ≫
          (O.compAssocIso (tensor Xo Xo') (identityFunctor.obj (B.tensor B')) (tensor Yo Yo') rfl
            rfl).hom →
      O.splitTensor (X := O.rightPairFunctor.obj Xo) (X' := O.rightPairFunctor.obj Xo') (Y := Yo)
            (Y' := Yo') rfl rfl ≫
          tensorMap (O.compAssocIso Xo (identityFunctor.obj B) Yo rfl rfl).hom
            (O.compAssocIso Xo' (identityFunctor.obj B') Yo' rfl rfl).hom =
        φ ≫ O.splitTensor (X := Xo) (X' := Xo') (Y := O.leftPairFunctor.obj Yo)
            (Y' := O.leftPairFunctor.obj Yo') rfl rfl := by
  intro μ hμ ν hν w w' φ hφ
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let a := identityFunctor.obj B
  let a' := identityFunctor.obj B'
  let XT := tensor Xo Xo'
  let YT := tensor Yo Yo'
  let i := identityFunctor.obj (B.tensor B')
  let c := identityComparison B B'
  let PR := O.rightPairFunctor.obj
  let PL := O.leftPairFunctor.obj
  let sX := O.splitTensor (X := Xo) (Y := a) (X' := Xo') (Y' := a') rfl rfl
  let sY := O.splitTensor (X := a) (Y := Yo) (X' := a') (Y' := Yo') rfl rfl
  let s₁ := O.splitTensor (X := PR Xo) (Y := Yo) (X' := PR Xo') (Y' := Yo') rfl rfl
  let s₂ := O.splitTensor (X := Xo) (Y := PL Yo) (X' := Xo') (Y' := PL Yo') rfl rfl
  let t := tensorMap (O.compAssocIso Xo a Yo rfl rfl).hom (O.compAssocIso Xo' a' Yo' rfl rfl).hom
  let αT := (O.compAssocIso XT i YT rfl rfl).hom
  let a₀ := (O.compAssocIso XT (tensor a a') YT rfl rfl).hom
  have hX : DefectHom.tgt sX = NetIso.id _ := O.splitTensor_tgt rfl rfl
  have hY : DefectHom.src sY = NetIso.id _ := O.splitTensor_src rfl rfl
  have hc : DefectHom.tgt c = NetIso.id _ := tgt_identityComparison B B'
  have hc' : DefectHom.src c = NetIso.id _ := src_identityComparison B B'
  let q := O.compMap (X := O.compObj XT (tensor a a') rfl) (X' := tensor (PR Xo) (PR Xo'))
    (Y := YT) (Y' := YT) rfl rfl sX (𝟙 YT) (comp_eqToHom_of_id hX rfl)
  let r := O.compMap (X := XT) (X' := XT) (Y := O.compObj (tensor a a') YT rfl)
    (Y' := tensor (PL Yo) (PL Yo')) rfl rfl (𝟙 XT) sY (comp_eqToHom_of_id rfl hY)
  let u := O.compMap (X := tensor (PR Xo) (PR Xo')) (X' := PR XT) (Y := YT) (Y' := YT) rfl rfl μ
    (𝟙 YT) w
  let v := O.compMap (X := XT) (X' := XT) (Y := tensor (PL Yo) (PL Yo')) (Y' := PL YT) rfl rfl
    (𝟙 XT) ν w'
  let cd := O.compMap (X := XT) (X' := XT) (Y := tensor a a') (Y' := i) rfl rfl (𝟙 XT) c
    (comp_eqToHom_of_id rfl hc')
  let dc := O.compMap (X := tensor a a') (X' := i) (Y := YT) (Y' := YT) rfl rfl c (𝟙 YT)
    (comp_eqToHom_of_id hc rfl)
  let cd' := O.compMap (X := O.compObj XT (tensor a a') rfl) (X' := O.compObj XT i rfl) (Y := YT)
    (Y' := YT) rfl rfl cd (𝟙 YT) (comp_eqToHom_of_id hc rfl)
  let dc' := O.compMap (X := XT) (X' := XT) (Y := O.compObj (tensor a a') YT rfl)
    (Y' := O.compObj i YT rfl) rfl rfl (𝟙 XT) dc (comp_eqToHom_of_id rfl hc')
  have h : a₀ ≫ r ≫ s₂ = q ≫ s₁ ≫ t :=
    O.compAssocIso_tensor (X := Xo) (Y := a) (Z := Yo) (X' := Xo') (Y' := a') (Z' := Yo')
      rfl rfl rfl rfl (comp_eqToHom_of_id rfl hY) (comp_eqToHom_of_id hX rfl)
  have h₁ : q ≫ u = cd' := O.compMap_comp_eq hμ (Category.id_comp _) _ _ _
  have h₂ : r ≫ v = dc' := O.compMap_comp_eq (Category.id_comp _) hν _ _ _
  have h₃ : cd' ≫ αT = a₀ ≫ dc' :=
    O.compAssocIso_natural (X := XT) (Y := tensor a a') (Z := YT) (X' := XT) (Y' := i) (Z' := YT)
      rfl rfl rfl rfl (𝟙 XT) c (𝟙 YT) (comp_eqToHom_of_id rfl hc') (comp_eqToHom_of_id hc rfl)
  have gen : ∀ {p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ : DefectObj} (f : p₁ ⟶ p₂) (g : p₂ ⟶ p₃) (g' : p₃ ⟶ p₄)
      (ψ : p₂ ⟶ p₅) (n : p₅ ⟶ p₄) (o : p₁ ⟶ p₆) (r : p₆ ⟶ p₅) (s : p₅ ⟶ p₇) (fg : p₁ ⟶ p₃)
      (rn : p₆ ⟶ p₄) (s₁ : p₂ ⟶ p₈) (t : p₈ ⟶ p₇), IsIso f → IsIso n →
      o ≫ r ≫ s = f ≫ s₁ ≫ t → ψ ≫ n = g ≫ g' → f ≫ g = fg → r ≫ n = rn → fg ≫ g' = o ≫ rn →
        s₁ ≫ t = ψ ≫ s := by
    intro _ _ _ _ _ _ _ _ f g g' ψ n o r s fg rn s₁ t _ _ e₁ e₂ e₃ e₄ e₅
    have hψ : f ≫ ψ = o ≫ r := by
      rw [← cancel_mono n, Category.assoc, Category.assoc, e₂, e₄, ← e₅, ← e₃, Category.assoc]
    rw [← cancel_epi f, ← e₁, reassoc_of% hψ]
  exact gen q u αT φ v a₀ r s₂ cd' dc' s₁ t (IsGroupoid.all_isIso q) (IsGroupoid.all_isIso v)
    h hφ h₁ h₂ h₃

end Operations

end FieldTheoryResults.ConformalNets
