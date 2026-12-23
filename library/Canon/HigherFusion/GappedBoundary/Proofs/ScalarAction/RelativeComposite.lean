/-
Products with a factor in a contractible source, along composition of arrows.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.ClosedWitness
import Canon.Lemmas.HigherCat.TripleSpace
import Canon.Lemmas.HigherFusion.GappedBoundary.ScalarAction.UnitFactorComposite

/-!
# Composition of arrows with a factor in a contractible source

Let `I : X ⟶ Y` have retractions `R`, `Q` and a map `S` with `I ≫ S = Z ≫ v` for `v : U ⟶ V`,
the source contractible. A morphism of arrows of `Y` between images from `X` relates its two
retractions through its image in the arrows of `V` with ends in `U`. If that image is a conjugate
of `φ` followed by a morphism of `U`, so is one relating the composites with a fixed second arrow.

* `HigherFusion.compSpaceMapTo`: the map of witnesses induced by a map, with named ends.
* `HigherFusion.exists_factor_compComposite`: the statement.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

noncomputable section

namespace HigherFusion

section Witnesses

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map of composition witnesses induced by a map that carries the three objects to given
ones. -/
def compSpaceMapTo (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj} (hx : objMap f x = x')
    (hy : objMap f y = y') (hz : objMap f z = z') : X.compSpace x y z ⟶ Y.compSpace x' y' z' :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋2⦌)) (𝟙 _)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)))
    (by
      ext : 1
      · simp
      · ext : 1 <;> simp)
    (by
      subst hx hy hz
      ext : 1
      · simp [objPoint_comp_curryMap]
      · ext : 1 <;> simp [objPoint_comp_curryMap])

variable (f : X ⟶ Y) {x y z : X.Obj} {x' y' z' : Y.Obj} (hx : objMap f x = x')
  (hy : objMap f y = y') (hz : objMap f z = z')

/-- The three sides of the image of a witness are the images of its sides. -/
theorem compSpaceMapTo_comp_sides :
    compSpaceMapTo f hx hy hz ≫ Y.compFirst x' y' z' =
        X.compFirst x y z ≫ homSpaceMapOfEq f hx hy ∧
      compSpaceMapTo f hx hy hz ≫ Y.compSecond x' y' z' =
        X.compSecond x y z ≫ homSpaceMapOfEq f hy hz ∧
      compSpaceMapTo f hx hy hz ≫ Y.compComposite x' y' z' =
        X.compComposite x y z ≫ homSpaceMapOfEq f hx hz := by
  subst hx hy hz
  exact ⟨compSpaceMap_comp_compFirst f x y z, compSpaceMap_comp_compSecond f x y z,
    compSpaceMap_comp_compComposite f x y z⟩

/-- Maps of witnesses compose. -/
theorem compSpaceMapTo_comp (g : Y ⟶ Z) {x'' y'' z'' : Z.Obj} (hx' : objMap g x' = x'')
    (hy' : objMap g y' = y'') (hz' : objMap g z' = z'') :
    compSpaceMapTo f hx hy hz ≫ compSpaceMapTo g hx' hy' hz' =
      compSpaceMapTo (f ≫ g) (show objMap (f ≫ g) x = x'' by subst hx hx'; rfl)
        (show objMap (f ≫ g) y = y'' by subst hy hy'; rfl)
        (show objMap (f ≫ g) z = z'' by subst hz hz'; rfl) := by
  subst hx hy hz hx' hy' hz'
  exact (compSpaceMap_comp x y z f g).symm

/-- Equal maps induce the same map of witnesses. -/
theorem compSpaceMapTo_congr {g : X ⟶ Y} (h : f = g) :
    compSpaceMapTo f hx hy hz = compSpaceMapTo g (h ▸ hx) (h ▸ hy) (h ▸ hz) := by
  subst h
  rfl

/-- A map equal to the identity induces the identity of witnesses. -/
theorem compSpaceMapTo_eq_id {g : X ⟶ X} (h : g = 𝟙 X) (hx : objMap g x = x)
    (hy : objMap g y = y) (hz : objMap g z = z) :
    compSpaceMapTo g hx hy hz = 𝟙 _ := by
  subst h
  exact compSpaceMap_id x y z

end Witnesses

variable {n : ℕ} {U V U' V' : NUpleSimplicialSpace.{u} (n + 1)}

/-- The witnesses over given objects as witnesses with vertices in a source are natural. -/
theorem compSpaceMapTo_comp_toRelWitness {v : U ⟶ V} {v' : U' ⟶ V'} (a : U ⟶ U') (b : V ⟶ V')
    (h : v ≫ b = a ≫ v') (e e' e'' : U.Obj) :
    compSpaceMapTo b (congrArg (fun t => objMap t e) h) (congrArg (fun t => objMap t e') h)
        (congrArg (fun t => objMap t e'') h) ≫
      compSpaceToRelWitness v' (objMap a e) (objMap a e') (objMap a e'') =
      compSpaceToRelWitness v e e' e'' ≫ relWitnessMap a b h := by
  refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · simp
  · ext : 1
    · simp [objPoint_comp_curryMap]
    · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp

section Factor

variable {m : ℕ} {U V X Y : NUpleSimplicialSpace.{u} (m + 2)} {v : U ⟶ V} {I : X ⟶ Y}
  {R Q : Y ⟶ X} {S : Y ⟶ V} {Z : X ⟶ U}

/-- A map of arrows between objects of `X` to the arrows of `U`. -/
def sourceSide (Z : X ⟶ U) (a b : X.Obj) : X.homSpace a b ⟶ relHom (𝟙 U) :=
  homSpaceMap Z a b ≫ homSpaceToRelHom (𝟙 U) (objMap Z a) (objMap Z b)

/-- The image among arrows with ends in the source of an arrow between images. -/
def targetSide (h : I ≫ S = Z ≫ v) (a b : X.Obj) :
    Y.homSpace (objMap I a) (objMap I b) ⟶ relHom v :=
  homSpaceMapOfEq S (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h) ≫
    homSpaceToRelHom v (objMap Z a) (objMap Z b)

/-- The arrows between images from `X` that come from `X` have sides in `U`. -/
theorem homSpaceMap_comp_targetSide (h : I ≫ S = Z ≫ v) (a b : X.Obj) :
    homSpaceMapOfEq I rfl rfl ≫ targetSide h a b =
      sourceSide Z a b ≫ relHomMap (𝟙 U) v rfl := by
  unfold targetSide sourceSide
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
    ((Category.assoc _ _ _).trans ((congrArg (homSpaceMap Z a b ≫ ·)
      (homSpaceToRelHom_comp_relHomMap (𝟙 U) v rfl (objMap Z a) (objMap Z b)).symm).trans
        (Category.assoc _ _ _).symm))
  exact (homSpaceMapOfEq_comp I S (x := a) (y := b) rfl rfl _ _
    (congrArg (fun t => objMap t a) h) (congrArg (fun t => objMap t b) h)).symm.trans
    ((homSpaceMapOfEq_congr h _ _ rfl rfl).trans
      (homSpaceMapOfEq_comp Z v rfl rfl rfl rfl rfl rfl))

variable (hR : I ≫ R = 𝟙 X) (hQ : I ≫ Q = 𝟙 X) (hS : I ≫ S = Z ≫ v)

/-- A retraction on the arrows between two images. -/
def retractSide {R : Y ⟶ X} (hR : I ≫ R = 𝟙 X) (a b : X.Obj) :
    Y.homSpace (objMap I a) (objMap I b) ⟶ X.homSpace a b :=
  homSpaceMapOfEq R (congrArg (fun t => objMap t a) hR) (congrArg (fun t => objMap t b) hR)

/-- A retraction takes the images of arrows back. -/
theorem homSpaceMap_comp_retractSide (a b : X.Obj) :
    homSpaceMapOfEq I rfl rfl ≫ retractSide hR a b = 𝟙 (X.homSpace a b) := by
  unfold retractSide
  refine (homSpaceMapOfEq_comp I R (x := a) (y := b) rfl rfl _ _
    (congrArg (fun t => objMap t a) hR) (congrArg (fun t => objMap t b) hR)).symm.trans ?_
  refine (homSpaceMapOfEq_congr hR _ _ rfl rfl).trans (homSpaceMapOfEq_id a b rfl rfl)

/-- Composition with a fixed arrow on either side carries products with a factor in the source to
such products. -/
theorem exists_factor_compComposite (sU : IsNFoldSegal U)
    (hU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (hV : IsCompleteNFoldSegal V)
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (e : U.Obj) {a b c : X.Obj}
    {Iab : X.homSpace a b ⟶ Y.homSpace (objMap I a) (objMap I b)}
    (hIab : Iab = homSpaceMapOfEq I rfl rfl)
    {Ibc : X.homSpace b c ⟶ Y.homSpace (objMap I b) (objMap I c)}
    (hIbc : Ibc = homSpaceMapOfEq I rfl rfl)
    {Iac : X.homSpace a c ⟶ Y.homSpace (objMap I a) (objMap I c)}
    (hIac : Iac = homSpaceMapOfEq I rfl rfl)
    {Rab Qab : Y.homSpace (objMap I a) (objMap I b) ⟶ X.homSpace a b}
    (hRab : Rab = retractSide hR a b) (hQab : Qab = retractSide hQ a b)
    {Rbc Qbc : Y.homSpace (objMap I b) (objMap I c) ⟶ X.homSpace b c}
    (hRbc : Rbc = retractSide hR b c) (hQbc : Qbc = retractSide hQ b c)
    {Rac Qac : Y.homSpace (objMap I a) (objMap I c) ⟶ X.homSpace a c}
    (hRac : Rac = retractSide hR a c) (hQac : Qac = retractSide hQ a c)
    {Fab : Y.homSpace (objMap I a) (objMap I b) ⟶ relHom v} (hFab : Fab = targetSide hS a b)
    {Fbc : Y.homSpace (objMap I b) (objMap I c) ⟶ relHom v} (hFbc : Fbc = targetSide hS b c)
    {Fac : Y.homSpace (objMap I a) (objMap I c) ⟶ relHom v} (hFac : Fac = targetSide hS a c)
    {Zab : X.homSpace a b ⟶ relHom (𝟙 U)} (hZab : Zab = sourceSide Z a b)
    {Zbc : X.homSpace b c ⟶ relHom (𝟙 U)} (hZbc : Zbc = sourceSide Z b c)
    {Zac : X.homSpace a c ⟶ relHom (𝟙 U)} (hZac : Zac = sourceSide Z a c)
    {p q : hoCat (X.compSpace a b c)} (w w' : p ⟶ q)
    (h₁ : hoCat.map Iab ⋙ hoCat.map Rab = 𝟭 _) (h₂ : hoCat.map Iab ⋙ hoCat.map Qab = 𝟭 _)
    (h₃ : hoCat.map Iab ⋙ hoCat.map Fab =
      hoCat.map Zab ⋙ hoCat.map (relHomMap (𝟙 U) v rfl))
    (l₁ : hoCat.map Ibc ⋙ hoCat.map Rbc = 𝟭 _) (l₂ : hoCat.map Ibc ⋙ hoCat.map Qbc = 𝟭 _)
    (l₃ : hoCat.map Ibc ⋙ hoCat.map Fbc =
      hoCat.map Zbc ⋙ hoCat.map (relHomMap (𝟙 U) v rfl))
    (k₁ : hoCat.map Iac ⋙ hoCat.map Rac = 𝟭 _) (k₂ : hoCat.map Iac ⋙ hoCat.map Qac = 𝟭 _)
    (k₃ : hoCat.map Iac ⋙ hoCat.map Fac =
      hoCat.map Zac ⋙ hoCat.map (relHomMap (𝟙 U) v rfl))
    {A : hoCat (relHom v)} (φ : A ⟶ A) :
    ((hoCat.map (X.compSecond a b c)).map w = (hoCat.map (X.compSecond a b c)).map w' →
      IsUnitFactor h₁ h₂ h₃ φ ((hoCat.map (X.compFirst a b c)).map w)
          ((hoCat.map (X.compFirst a b c)).map w') →
        IsUnitFactor k₁ k₂ k₃ φ ((hoCat.map (X.compComposite a b c)).map w)
          ((hoCat.map (X.compComposite a b c)).map w')) ∧
    ((hoCat.map (X.compFirst a b c)).map w = (hoCat.map (X.compFirst a b c)).map w' →
      IsUnitFactor l₁ l₂ l₃ φ ((hoCat.map (X.compSecond a b c)).map w)
          ((hoCat.map (X.compSecond a b c)).map w') →
        IsUnitFactor k₁ k₂ k₃ φ ((hoCat.map (X.compComposite a b c)).map w)
          ((hoCat.map (X.compComposite a b c)).map w')) := by
  subst hIab hIbc hIac hRab hQab hRbc hQbc hRac hQac hFab hFbc hFac hZab hZbc hZac
  have spY := isPairSpan_comp hY (objMap I a) (objMap I b) (objMap I c)
  have spX := isPairSpan_comp hX a b c
  have := spY.isEquivalence
  have := spX.isEquivalence
  have := spY.symm.isEquivalence
  have := spX.symm.isEquivalence
  have kU := sU.kanComplex_level
  let ez := fun t : X.Obj => congrArg (fun r => objMap r t) hS
  let er := fun t : X.Obj => congrArg (fun r => objMap r t) hR
  let eq' := fun t : X.Obj => congrArg (fun r => objMap r t) hQ
  have sq : ∀ {A B B' C : NUpleSimplicialSpace.{u} (m + 1)} {f : A ⟶ B} {g : B ⟶ C}
      {f' : A ⟶ B'} {g' : B' ⟶ C}, f ≫ g = f' ≫ g' →
      hoCat.map f ⋙ hoCat.map g = hoCat.map f' ⋙ hoCat.map g' := fun h =>
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_comp _ _))
  have ret : ∀ {A B : NUpleSimplicialSpace.{u} (m + 1)} {f : A ⟶ B} {g : B ⟶ A}, f ≫ g = 𝟙 A →
      hoCat.map f ⋙ hoCat.map g = 𝟭 _ := fun h =>
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map h).trans (hoCat.map_id _))
  let IW := compSpaceMapTo I (x := a) (y := b) (z := c) rfl rfl rfl
  let RW := compSpaceMapTo R (er a) (er b) (er c)
  let QW := compSpaceMapTo Q (eq' a) (eq' b) (eq' c)
  let FW := compSpaceMapTo S (ez a) (ez b) (ez c) ≫
    compSpaceToRelWitness v (objMap Z a) (objMap Z b) (objMap Z c)
  let ZW := compSpaceMapTo Z (x := a) (y := b) (z := c) rfl rfl rfl ≫
    compSpaceToRelWitness (𝟙 U) (objMap Z a) (objMap Z b) (objMap Z c)
  let UW := relWitnessMap (𝟙 U) v rfl
  obtain ⟨iI₂, iI₀, iI₁⟩ := compSpaceMapTo_comp_sides I (x := a) (y := b) (z := c) rfl rfl rfl
  obtain ⟨iR₂, iR₀, iR₁⟩ := compSpaceMapTo_comp_sides R (er a) (er b) (er c)
  obtain ⟨iQ₂, iQ₀, iQ₁⟩ := compSpaceMapTo_comp_sides Q (eq' a) (eq' b) (eq' c)
  obtain ⟨iS₂, iS₀, iS₁⟩ := compSpaceMapTo_comp_sides S (ez a) (ez b) (ez c)
  obtain ⟨iZ₂, iZ₀, iZ₁⟩ := compSpaceMapTo_comp_sides Z (x := a) (y := b) (z := c) rfl rfl rfl
  obtain ⟨τ₂, τ₀, τ₁⟩ := compSpaceToRelWitness_comp_side v (objMap Z a) (objMap Z b) (objMap Z c)
  obtain ⟨π₂, π₀, π₁⟩ :=
    compSpaceToRelWitness_comp_side (𝟙 U) (objMap Z a) (objMap Z b) (objMap Z c)
  have hWR : IW ≫ RW = 𝟙 _ := (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans
    (compSpaceMapTo_eq_id hR _ _ _)
  have hWQ : IW ≫ QW = 𝟙 _ := (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans
    (compSpaceMapTo_eq_id hQ _ _ _)
  have hWF : IW ≫ FW = ZW ≫ UW := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
      ((Category.assoc _ _ _).trans ((congrArg
        (compSpaceMapTo Z (x := a) (y := b) (z := c) rfl rfl rfl ≫ ·)
          (compSpaceMapTo_comp_toRelWitness (𝟙 U) v rfl (objMap Z a) (objMap Z b)
              (objMap Z c))).trans
            (Category.assoc _ _ _).symm))
    exact (compSpaceMapTo_comp _ _ _ _ _ _ _ _).trans ((compSpaceMapTo_congr _ _ _ _ hS).trans
      (compSpaceMapTo_comp _ _ _ _ _ _ _ _).symm)
  have hVU := subsingleton_hom_of_contractible (CellSeparation.isNFoldSegal_relHom (𝟙 U) sU sU)
    (isWeakEquivalence_toUnit_relHom (𝟙 U) hU kU kU hU)
  have sF₂ : hoCat.map FW ⋙ hoCat.map (relWitnessFirst v) =
      hoCat.map (Y.compFirst _ _ _) ⋙ hoCat.map (targetSide hS a b) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) τ₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iS₂).trans (Category.assoc _ _ _))))))
  have sF₀ : hoCat.map FW ⋙ hoCat.map (relWitnessSecond v) =
      hoCat.map (Y.compSecond _ _ _) ⋙ hoCat.map (targetSide hS b c) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) τ₀).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iS₀).trans (Category.assoc _ _ _))))))
  have sF₁ : hoCat.map FW ⋙ hoCat.map (relWitnessComposite v) =
      hoCat.map (Y.compComposite _ _ _) ⋙ hoCat.map (targetSide hS a c) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) τ₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iS₁).trans (Category.assoc _ _ _))))))
  have sZ₂ : hoCat.map ZW ⋙ hoCat.map (relWitnessFirst (𝟙 U)) =
      hoCat.map (X.compFirst a b c) ⋙ hoCat.map (sourceSide Z a b) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) π₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iZ₂).trans (Category.assoc _ _ _))))))
  have sZ₀ : hoCat.map ZW ⋙ hoCat.map (relWitnessSecond (𝟙 U)) =
      hoCat.map (X.compSecond a b c) ⋙ hoCat.map (sourceSide Z b c) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) π₀).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iZ₀).trans (Category.assoc _ _ _))))))
  have sZ₁ : hoCat.map ZW ⋙ hoCat.map (relWitnessComposite (𝟙 U)) =
      hoCat.map (X.compComposite a b c) ⋙ hoCat.map (sourceSide Z a c) :=
    (sq ((Category.assoc _ _ _).trans ((congrArg (compSpaceMapTo _ _ _ _ ≫ ·) π₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) iZ₁).trans (Category.assoc _ _ _))))))
  constructor <;> rintro hw ⟨t, ht, ht', ρ, i, hs⟩
  · exact exists_unitFactor_composite (U := hoCat.map (relHomMap (𝟙 U) v rfl))
      (D₂ := hoCat.map (Y.compFirst _ _ _)) (D₀ := hoCat.map (Y.compSecond _ _ _))
      (d₂ := hoCat.map (X.compFirst a b c)) (d₀ := hoCat.map (X.compSecond a b c))
      (IW := hoCat.map IW) (PW := hoCat.map RW) (QW := hoCat.map QW) (FW := hoCat.map FW)
      (ZW := hoCat.map ZW) (UW := hoCat.map UW)
      (P₀ := hoCat.map (retractSide hR b c)) (Q₀ := hoCat.map (retractSide hQ b c))
      (F₀ := hoCat.map (targetSide hS b c)) (Z₀ := hoCat.map (sourceSide Z b c))
      (τ₂ := hoCat.map (relWitnessFirst v)) (τ₀ := hoCat.map (relWitnessSecond v))
      (τ₁ := hoCat.map (relWitnessComposite v)) (ρ₂ := hoCat.map (relWitnessFirst (𝟙 U)))
      (ρ₀ := hoCat.map (relWitnessSecond (𝟙 U))) (ρ₁ := hoCat.map (relWitnessComposite (𝟙 U)))
      hVU (sq iI₂) (sq iI₀) (sq iI₁) h₁ l₁ k₁ (ret hWR)
      (sq iR₂) (sq iR₀) (sq iR₁) h₂ l₂ k₂ (ret hWQ)
      (sq iQ₂) (sq iQ₀) (sq iQ₁) h₃ l₃ k₃ (sq hWF)
      sF₂ sF₀ sF₁ sZ₂ sZ₁
      (sq (relWitnessMap_comp_first _ _ _)) (sq (relWitnessMap_comp_second _ _ _))
      (sq (relWitnessMap_comp_composite _ _ _)) sZ₀
      (fun M r _ φ i g₂ g₀ => exists_conjugate_relWitness v sU hU hV e M r φ i g₂ g₀)
      w w' hw ht ht' hs
  · exact exists_unitFactor_composite (U := hoCat.map (relHomMap (𝟙 U) v rfl))
      (D₂ := hoCat.map (Y.compSecond _ _ _)) (D₀ := hoCat.map (Y.compFirst _ _ _))
      (d₂ := hoCat.map (X.compSecond a b c)) (d₀ := hoCat.map (X.compFirst a b c))
      (IW := hoCat.map IW) (PW := hoCat.map RW) (QW := hoCat.map QW) (FW := hoCat.map FW)
      (ZW := hoCat.map ZW) (UW := hoCat.map UW)
      (P₀ := hoCat.map (retractSide hR a b)) (Q₀ := hoCat.map (retractSide hQ a b))
      (F₀ := hoCat.map (targetSide hS a b)) (Z₀ := hoCat.map (sourceSide Z a b))
      (τ₂ := hoCat.map (relWitnessSecond v)) (τ₀ := hoCat.map (relWitnessFirst v))
      (τ₁ := hoCat.map (relWitnessComposite v)) (ρ₂ := hoCat.map (relWitnessSecond (𝟙 U)))
      (ρ₀ := hoCat.map (relWitnessFirst (𝟙 U))) (ρ₁ := hoCat.map (relWitnessComposite (𝟙 U)))
      hVU (sq iI₀) (sq iI₂) (sq iI₁) l₁ h₁ k₁ (ret hWR)
      (sq iR₀) (sq iR₂) (sq iR₁) l₂ h₂ k₂ (ret hWQ)
      (sq iQ₀) (sq iQ₂) (sq iQ₁) l₃ h₃ k₃ (sq hWF)
      sF₀ sF₂ sF₁ sZ₀ sZ₁
      (sq (relWitnessMap_comp_second _ _ _)) (sq (relWitnessMap_comp_first _ _ _))
      (sq (relWitnessMap_comp_composite _ _ _)) sZ₂
      (fun M r _ φ i g₂ g₀ => exists_conjugate_relWitness_second v sU hU hV e M r φ i g₂ g₀)
      w w' hw ht ht' hs

end Factor

end HigherFusion
