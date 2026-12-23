/-
The cells of strips in the reading of the algebra of a balanced braided category.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripReading
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingLaws

/-!
# Cells of strips in the reading of a disk algebra

The reading of the disk algebra of a balanced braided category has coordinates in that category,
given by the inverse of the coordinate of one plane and of the projections. On them the standard
isotopies of strips act as the associator, the unitors, the braiding and the twist, and the
multiplication is the tensor product itself, up to the isomorphisms of the coordinates with the
objects of given labels.

## Main definitions

* `coordinatesOfProjections`: the coordinates from jointly invertible projections.
* `tensorIn`: the multiplication at given labels is the tensor product.

## Main results

* `exists_stripCells_of_generatorCells`: the cells of strips from generators in variables.
* `exists_stripCells_readFunctor`: the cells of strips in the reading.
-/

universe w v u

open CategoryTheory MonoidalCategory Canon Simplicial Opposite PrTensor PrTensor.PrOp.Fam
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

section Labels

variable {A : Type u} [Category.{v} A] {B : Type u} [Category.{v} B]

/-- An isomorphism over a fully faithful functor, lifted. -/
def liftIso {C : Type*} [Category C] (u : B ⥤ A) [u.Full] [u.Faithful] {X Y : C ⥤ B}
    (e : X ⋙ u ≅ Y ⋙ u) : X ≅ Y :=
  NatIso.ofComponents (fun c => u.preimageIso (e.app c)) fun f => u.map_injective (by
    simpa using e.hom.naturality f)

theorem map_liftIso_hom_app {C : Type*} [Category C] (u : B ⥤ A) [u.Full] [u.Faithful]
    {X Y : C ⥤ B} (e : X ⋙ u ≅ Y ⋙ u) (c : C) :
    u.map ((liftIso u e).hom.app c) = e.hom.app c := by
  simp [liftIso]

variable [MonoidalCategory A]

/-- Coordinates are isomorphic to given labels, the multiplication in them being a given one. -/
theorem exists_isos_labels {D : Type u} [Category.{v} D] (u : B ⥤ A) (hu : u.IsEquivalence)
    (w : D ⥤ (Fin 2 → A)) (hw : w.IsEquivalence) {M : D ⥤ B} (μ : M ⋙ u ≅ w ⋙ tensorPair A)
    {one L₁ : A ⥤ B} {m₂ L₂ : (Fin 2 → A) ⥤ D} (ε : one ⋙ u ≅ 𝟭 A) (ι₁ : L₁ ⋙ u ≅ 𝟭 A)
    (τ : m₂ ⋙ w ≅ 𝟭 _) (ι₂ : L₂ ⋙ w ≅ 𝟭 _) (V : m₂ ⋙ M ≅ tensorPair A ⋙ one)
    (t : L₂ ⋙ M ≅ tensorPair A ⋙ L₁)
    (hV : ∀ x, u.map (V.hom.app x) ≫ ε.hom.app _ =
      μ.hom.app (m₂.obj x) ≫ (tensorPair A).map (τ.hom.app x))
    (ht : ∀ x, u.map (t.hom.app x) ≫ ι₁.hom.app _ =
      μ.hom.app (L₂.obj x) ≫ (tensorPair A).map (ι₂.hom.app x)) :
    ∃ (η₁ : one ≅ L₁) (η₂ : m₂ ≅ L₂), ∀ x,
      V.hom.app x = M.map (η₂.hom.app x) ≫ t.hom.app x ≫ η₁.inv.app _ := by
  refine ⟨liftIso u (ε ≪≫ ι₁.symm), liftIso w (τ ≪≫ ι₂.symm), fun x =>
    u.map_injective ((cancel_mono (ε.hom.app _)).1 ((hV x).trans ?_))⟩
  have h₂ : w.map ((liftIso w (τ ≪≫ ι₂.symm)).hom.app x) =
      τ.hom.app x ≫ ι₂.inv.app x := map_liftIso_hom_app w _ x
  have h₁ : u.map ((liftIso u (ε ≪≫ ι₁.symm)).inv.app ((tensorPair A).obj x)) ≫
      ε.hom.app ((tensorPair A).obj x) = ι₁.hom.app ((tensorPair A).obj x) := by
    simp [liftIso]
  have h := μ.hom.naturality ((liftIso w (τ ≪≫ ι₂.symm)).hom.app x)
  simp only [Functor.comp_map] at h
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  refine Eq.trans ?_ (congrArg (fun z => u.map (M.map _) ≫ z)
    ((congrArg (u.map (t.hom.app x) ≫ ·) h₁).trans (ht x))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h)).symm
  rw [Category.assoc, h₂]
  erw [← (tensorPair A).map_comp]
  rw [Category.assoc]
  refine congrArg (fun z => _ ≫ (tensorPair A).map z) ?_
  exact ((congrArg (τ.hom.app x ≫ ·) (ι₂.inv_hom_id_app x)).trans (Category.comp_id _)).symm

end Labels

section Generic

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {hP : ∀ n, P (planes.{w} n)} {A : Type u} [Category.{v} A]
  (u : F.obj (planesObj hP 1) ⥤ A)

/-- The coordinates given by jointly invertible projections and a variable of one plane. -/
def coordinatesOfProjections [u.IsEquivalence]
    (hproj : ∀ n, (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).IsEquivalence) :
    PlaneCoordinates F A where
  mem := hP
  one := u.inv
  mult n := haveI := hproj n
    (Functor.pi fun _ : Fin n => u.inv) ⋙
      (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).inv
  projIso {n} i := haveI := hproj n
    NatIso.ofComponents
      (fun x => Pi.isoApp ((Functor.pi' fun j : Fin n =>
        planesMap F hP (projectHom j)).asEquivalence.counitIso.app
          ((Functor.pi fun _ : Fin n => u.inv).obj x)) i)
      fun φ => congrFun ((Functor.pi' fun j : Fin n =>
        planesMap F hP (projectHom j)).asEquivalence.counitIso.hom.naturality
          ((Functor.pi fun _ : Fin n => u.inv).map φ)) i
  fullyFaithful n := haveI := hproj n
    (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).asEquivalence
      |>.fullyFaithfulFunctor

/-- **Coordinates with the cells of strips**, from generators in variables. -/
theorem exists_stripCells_of_generatorCells [MonoidalCategory A] [BraidedCategory A]
    [BalancedBraided A] {w₂ : F.obj (planesObj hP 2) ⥤ (Fin 2 → A)}
    {w₃ : F.obj (planesObj hP 3) ⥤ (Fin 3 → A)} (hu : u.IsEquivalence) (hw₃ : w₃.IsEquivalence)
    (hproj : ∀ n, (Functor.pi' fun j : Fin n => planesMap F hP (projectHom j)).IsEquivalence)
    (h₂ : ∀ j, ∃ G : A ⥤ A,
      Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ (w₂ ⋙ Pi.eval _ j) ⋙ G))
    (h₃ : ∃ G : A ⥤ A,
      Nonempty (planesMap F hP (projectHom (1 : Fin 3)) ⋙ u ≅ (w₃ ⋙ Pi.eval _ 1) ⋙ G))
    {cA cL cR cB}
    (G : GeneratorCells u w₂ w₃ (planesMap F hP unitMap.toHom) (planesMap F hP mulMap.toHom)
      (planesMap F hP mulLeftMap.toHom) (planesMap F hP mulRightMap.toHom)
      (planesMap F hP unitLeftMap.toHom) (planesMap F hP unitRightMap.toHom)
      (planesMap F hP swapMap.toHom) cA cL cR cB)
    (hA : ∀ z, (planesComp mulLeftMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cA z =
      ((F.map (planesObj hP 3) (planesObj hP 1)).map (pathClass planesAssocPath.{w})).app z ≫
        (planesComp mulRightMap.toHom mulMap.toHom _ rfl).hom.app z)
    (hL : ∀ z,
      ((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass planesLeftUnitPath.{w})).app z ≫
        (planesComp unitLeftMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cL z =
      (F.mapId (planesObj hP 1)).hom.app z)
    (hR : ∀ z,
      ((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass planesRightUnitPath.{w})).app z ≫
        (planesComp unitRightMap.toHom mulMap.toHom _ rfl).hom.app z ≫ cR z =
      (F.mapId (planesObj hP 1)).hom.app z)
    (hB : ∀ z, cB z =
      ((F.map (planesObj hP 2) (planesObj hP 1)).map (pathClass mulSwapPath.{w})).app z ≫
        (planesComp swapMap.toHom mulMap.toHom _ rfl).hom.app z)
    (hT : ∀ (q : Path (𝟙 (planes.{w} 1)) (𝟙 (planes.{w} 1))),
      (∀ t, q t = (rotationIsotopy t).toHom) → ∀ z,
      u.map (((F.map (planesObj hP 1) (planesObj hP 1)).map (pathClass q)).app z) ≫
        u.map ((F.mapId (planesObj hP 1)).hom.app z) =
      u.map ((F.mapId (planesObj hP 1)).hom.app z) ≫ (BalancedBraided.twist (u.obj z)).hom) :
    ∃ (K : PlaneCoordinates F A) (C : StripCells K) (ε : K.one ⋙ u ≅ 𝟭 A)
      (τ : K.mult 2 ⋙ w₂ ≅ 𝟭 _), ∀ x,
        u.map (C.mul.hom.app x) ≫ ε.hom.app _ =
          G.mulIso.hom.app ((K.mult 2).obj x) ≫ (tensorPair A).map (τ.hom.app x) := by
  have p₂ := nonempty_projIso_two u w₂
    (fun j => (h₂ j).imp fun G ⟨e⟩ => ⟨e ≪≫ Functor.associator _ _ _⟩) G.unitLeft₁ G.unitRight₀
  have p₃ := nonempty_projIso_three u w₂ w₃
    (h₃.imp fun G ⟨e⟩ => ⟨e ≪≫ Functor.associator _ _ _⟩) p₂ G.mulIso G.left₀ G.left₁ G.right₀
  obtain ⟨C, hC'⟩ : ∃ C : StripCells (coordinatesOfProjections u hproj),
      C.mul = PlaneCoordinates.mulValue (coordinatesOfProjections u hproj)
        u.asEquivalence.counitIso (fun j => (p₂ j).some) G.mulIso := by
    refine PlaneCoordinates.exists_stripCells (coordinatesOfProjections u hproj)
      u.asEquivalence.counitIso (fun j => (p₂ j).some) (fun j => (p₃ j).some) G ?_ ?_ ?_ ?_ hT
    · intro q hq z
      obtain rfl : q = planesAssocPath := Path.ext (funext hq)
      exact hA z
    · intro q hq z
      obtain rfl : q = planesLeftUnitPath := Path.ext (funext hq)
      exact hL z
    · intro q hq z
      obtain rfl : q = planesRightUnitPath := Path.ext (funext hq)
      exact hR z
    · intro q hq z
      obtain rfl : q = mulSwapPath := Path.ext (funext hq)
      exact hB z
  refine ⟨coordinatesOfProjections u hproj, C, u.asEquivalence.counitIso,
    PlaneCoordinates.coordsIso (coordinatesOfProjections u hproj) u.asEquivalence.counitIso
      (fun j => (p₂ j).some), fun x => ?_⟩
  rw [hC']
  exact PlaneCoordinates.reading_mulValue (coordinatesOfProjections u hproj)
    u.asEquivalence.counitIso (fun j => (p₂ j).some) G.mulIso x

end Generic

section Cells

variable {k : Type w} [CommRing k] {X Y : PrOp.Fam.{w} k}

theorem cellApp_shift {f g g' h : X ⟶ Y} (a : f ⟶ g) (b : f ⟶ h) (c : h ⟶ g') (x : X.total) :
    cellApp a x ≫ cellApp (Groupoid.inv a ≫ b ≫ c) x = cellApp b x ≫ cellApp c x := by
  rw [← cellApp_comp, ← cellApp_comp, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem cellApp_to_id {e f g i : X ⟶ Y} (p : e ⟶ f) (c : f ⟶ g) (hi : e = i) (x : X.total) :
    cellApp p x ≫ cellApp c x ≫
        cellApp (Groupoid.inv c ≫ Groupoid.inv p ≫ eqToHom hi) x =
      eqToHom (congrArg (fun t => (Hom.functor t).obj x) hi) := by
  rw [← cellApp_comp, ← cellApp_comp, ← Category.assoc c, Groupoid.comp_inv, Category.id_comp,
    ← Category.assoc, Groupoid.comp_inv, Category.id_comp, cellApp_eqToHom]

variable {A : CategoryTheory.Pr.{w, w, w + 1} k}

/-- The cell of an automorphism of the identity, in the variable. -/
theorem map_cellApp_twist (e₁ : X = single A) {i : X ⟶ X} (hi : i = 𝟙 X) {p : i ⟶ i}
    {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hp : HEq p (twistCell A θ)) (x : X.total) :
    (singleCoords e₁).map (cellApp p x) ≫
        (singleCoords e₁).map (eqToHom (congrArg (fun t => (Hom.functor t).obj x) hi)) =
      (singleCoords e₁).map (eqToHom (congrArg (fun t => (Hom.functor t).obj x) hi)) ≫
        θ.hom.app ((singleCoords e₁).obj x) := by
  subst e₁ hi
  obtain rfl := eq_of_heq hp
  simp only [eqToHom_refl]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  rfl

/-- A comparison of equal morphisms at given labels is an equality. -/
theorem exists_castIn_app_eq {C : Type*} [Category C] {X₀ Y₀ : PrOp.Fam.{w} k} {f : X ⟶ Y}
    {f₀ : X₀ ⟶ Y₀} (h : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀) (hY : Y = Y₀)
    {G : C ⥤ X₀.total} {H : C ⥤ Y₀.total} (hG : G ⋙ Hom.functor f₀ = H) (p : C) :
    ∃ e, (castIn h hX hY hG).hom.app p = eqToHom e := by
  subst hX hY hG
  obtain rfl : f = f₀ := by simpa using h
  exact ⟨rfl, Category.comp_id _⟩

theorem singleIn_comp_singleCoords (e₁ : X = single A) :
    (singleIn A ⋙ totalCast e₁.symm) ⋙ singleCoords e₁ = 𝟭 A.carrier := by
  subst e₁
  rfl

theorem pairLabels_comp_pairCoords (e₂ : X = pair A A) :
    (pairLabels A ⋙ totalCast e₂.symm) ⋙ pairCoords e₂ = 𝟭 _ := by
  subst e₂
  exact Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl

variable [MonoidalCategory A.carrier]

/-- The multiplication at given labels is the tensor product. -/
def tensorIn {X₁ X₂ : PrOp.Fam.{w} k} {m : X₂ ⟶ X₁}
    {hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
    (hm : (⟨X₂, X₁, m⟩ : Arr k) = ⟨pair A A, single A, tensorHom A hA⟩) (e₂ : X₂ = pair A A)
    (e₁ : X₁ = single A) :
    (pairLabels A ⋙ totalCast e₂.symm) ⋙ Hom.functor m ≅
      (tensorPair A.carrier ⋙ singleIn A) ⋙ totalCast e₁.symm :=
  castIn hm e₂ e₁ (pairLabels_comp_tensorHom hA)

end Cells

section Read

variable {k : Type w} [CommRing k]
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) → Prop}
  (D : CellMap k (familyPart P : SSet.{w + 2})) {hP : ∀ n, P (planes.{w + 1} n)}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [BalancedBraided A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- A reading with the generators in variables and the twist as the full turn has coordinates
with the cells of strips. -/
theorem exists_stripCells_of_read (e₁ : readObj D (planesObj hP 1) = single A)
    (e₂ : readObj D (planesObj hP 2) = pair A A)
    {hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
    (hm : (⟨_, _, readHom D (X := planesObj hP 2) (Y := planesObj hP 1) mulMap.toHom⟩ : Arr k) =
      ⟨pair A A, single A, tensorHom A hA⟩)
    {w₃ : (readFunctor D).obj (planesObj hP 3) ⥤ (Fin 3 → A.carrier)} (hw₃ : w₃.IsEquivalence)
    (hθ : ∀ x, θ.hom.app x = (BalancedBraided.twist x).hom)
    (hproj : ∀ n, (Functor.pi' fun j : Fin n =>
      planesMap (readFunctor D) hP (projectHom j)).IsEquivalence)
    (h₂ : ∀ j, ∃ G : A.carrier ⥤ A.carrier, Nonempty (planesMap (readFunctor D) hP (projectHom j) ⋙
      singleCoords e₁ ≅ (pairCoords e₂ ⋙ Pi.eval _ j) ⋙ G))
    (h₃ : ∃ G : A.carrier ⥤ A.carrier, Nonempty (planesMap (readFunctor D) hP
      (projectHom (1 : Fin 3)) ⋙ singleCoords e₁ ≅ (w₃ ⋙ Pi.eval _ 1) ⋙ G))
    (G : GeneratorCells (singleCoords e₁ : (readFunctor D).obj (planesObj hP 1) ⥤ A.carrier)
      (pairCoords e₂ : (readFunctor D).obj (planesObj hP 2) ⥤ (Fin 2 → A.carrier)) w₃
      (planesMap (readFunctor D) hP unitMap.toHom) (planesMap (readFunctor D) hP mulMap.toHom)
      (planesMap (readFunctor D) hP mulLeftMap.toHom)
      (planesMap (readFunctor D) hP mulRightMap.toHom)
      (planesMap (readFunctor D) hP unitLeftMap.toHom)
      (planesMap (readFunctor D) hP unitRightMap.toHom)
      (planesMap (readFunctor D) hP swapMap.toHom)
      (fun z => cellApp (Groupoid.inv (readComp D (X := planesObj hP 3) (Y := planesObj hP 2)
          (Z := planesObj hP 1) mulLeftMap.toHom mulMap.toHom _ rfl) ≫
        readPath D (X := planesObj hP 3) (Y := planesObj hP 1) planesAssocPath ≫
        readComp D (X := planesObj hP 3) (Y := planesObj hP 2) (Z := planesObj hP 1)
          mulRightMap.toHom mulMap.toHom _ rfl) z)
      (fun z => cellApp (Groupoid.inv (readComp D (X := planesObj hP 1) (Y := planesObj hP 2)
          (Z := planesObj hP 1) unitLeftMap.toHom mulMap.toHom _ rfl) ≫
        Groupoid.inv (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) planesLeftUnitPath) ≫
        eqToHom (readHom_id D)) z)
      (fun z => cellApp (Groupoid.inv (readComp D (X := planesObj hP 1) (Y := planesObj hP 2)
          (Z := planesObj hP 1) unitRightMap.toHom mulMap.toHom _ rfl) ≫
        Groupoid.inv (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) planesRightUnitPath) ≫
        eqToHom (readHom_id D)) z)
      fun z => cellApp (readPath D (X := planesObj hP 2) (Y := planesObj hP 1) mulSwapPath ≫
        readComp D (X := planesObj hP 2) (Y := planesObj hP 2) (Z := planesObj hP 1)
          swapMap.toHom mulMap.toHom _ rfl) z)
    (hμ : ∀ x, ∃ h, G.mulIso.hom.app x = eqToHom h)
    (hT : ∀ (q : Path (𝟙 (planes.{w + 1} 1)) (𝟙 (planes.{w + 1} 1))),
      (∀ t, q t = (rotationIsotopy t).toHom) →
        HEq (readPath D (X := planesObj hP 1) (Y := planesObj hP 1) q) (twistCell A θ)) :
    ∃ (K : PlaneCoordinates (readFunctor D) A.carrier)
      (eB : readObj D ⟨planes 1, K.mem 1⟩ = single A) (C : StripCells K)
      (η₁ : K.one ≅ singleIn A ⋙ totalCast e₁.symm)
      (η₂ : K.mult 2 ≅ pairLabels A ⋙ totalCast e₂.symm),
      ((K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) ∧
      ∀ x, C.mul.hom.app x = (planesMap (readFunctor D) hP mulMap.toHom).map (η₂.hom.app x) ≫
        (tensorIn hm e₂ e₁).hom.app x ≫ η₁.inv.app ((tensorPair A.carrier).obj x) := by
  obtain ⟨K, C, ε, τ, hV⟩ := exists_stripCells_of_generatorCells
    (singleCoords e₁ : (readFunctor D).obj (planesObj hP 1) ⥤ A.carrier)
    (isEquivalence_singleCoords e₁) hw₃ hproj h₂ h₃ G
    (fun z => cellApp_shift _ _ _ z)
    (fun z => (cellApp_to_id _ _ _ z).trans
      (eqToHom_app (functor_readHom_id D _) z).symm)
    (fun z => (cellApp_to_id _ _ _ z).trans
      (eqToHom_app (functor_readHom_id D _) z).symm)
    (fun z => cellApp_comp _ _ z)
    (fun q hq z => by
      have h := map_cellApp_twist e₁ (readHom_id D) (hT q hq) z
      rw [hθ] at h
      rw [readFunctor_mapId]
      simp only [eqToIso.hom]
      erw [eqToHom_app]
      exact h)
  obtain ⟨η₁, η₂, hη⟩ := exists_isos_labels
    (singleCoords e₁ : (readFunctor D).obj (planesObj hP 1) ⥤ A.carrier)
    (isEquivalence_singleCoords e₁) _ (isEquivalence_pairCoords e₂) G.mulIso ε
    (eqToIso (singleIn_comp_singleCoords e₁)) τ (eqToIso (pairLabels_comp_pairCoords e₂)) C.mul
    (tensorIn hm e₂ e₁) hV fun x => by
      obtain ⟨e, he⟩ : ∃ e, (tensorIn hm e₂ e₁).hom.app x = eqToHom e :=
        exists_castIn_app_eq hm e₂ e₁ (pairLabels_comp_tensorHom _) x
      obtain ⟨e', he'⟩ := hμ ((pairLabels A ⋙ totalCast e₂.symm).obj x)
      rw [he]
      erw [he', eqToHom_map, eqToIso.hom, eqToIso.hom, eqToHom_app, eqToHom_app, eqToHom_map,
        eqToHom_trans, eqToHom_trans]
  let ι : 𝟭 A.carrier ≅ K.one ⋙ oneEval e₁ :=
    ε.symm ≪≫ Functor.isoWhiskerLeft K.one (eqToIso (singleCoords_eq_oneEval e₁))
  exact ⟨K, e₁, C, η₁, η₂, ⟨Functor.isEquivalence_of_iso ι,
    isCocontinuousLinear_of_iso ι ⟨inferInstance, inferInstance, inferInstance⟩⟩, hη⟩

end Read

variable {k : Type w} [CommRing k] {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
  {A : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [BalancedBraided A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- **The reading of the disk algebra of a balanced braided category has coordinates with the
cells of strips**, whose one coordinate is a cocontinuous linear equivalence. -/
theorem exists_stripCells_readFunctor (hA : IsDiskAlgebraOf 𝔸 A θ)
    (hθ : ∀ x, θ.hom.app x = (BalancedBraided.twist x).hom) :
    ∃ (K : PlaneCoordinates (readFunctor (diskData 𝔸)) A.carrier)
      (eB : readObj (diskData 𝔸) ⟨Disk2Op.planes 1, K.mem 1⟩ = single A) (C : StripCells K)
      (η₁ : K.one ≅ singleIn A ⋙ totalCast (planesReadObj_one hA).symm)
      (η₂ : K.mult 2 ≅ pairLabels A ⋙ totalCast (planesReadObj_two hA).symm),
      ((K.one ⋙ oneEval eB).IsEquivalence ∧
        Canon.IsCocontinuousLinear k (K.one ⋙ oneEval eB)) ∧
      ∀ x, C.mul.hom.app x =
        (planesMap (readFunctor (diskData 𝔸)) isDiskFamily_planes.{w} mulMap.toHom).map
          (η₂.hom.app x) ≫
        (tensorIn (arr_mulMap hA) (planesReadObj_two hA) (planesReadObj_one hA)).hom.app x ≫
          η₁.inv.app ((tensorPair A.carrier).obj x) := by
  obtain ⟨hl, cl, hr, cr, pl, hSl, hSr, hTl, El⟩ := exists_tri_mul hA
  obtain ⟨ha, ca, pa, hSa, hTa, Ea⟩ := exists_tri_unitLeft hA
  obtain ⟨hb, cb, pb, hSb, hTb, Eb⟩ := exists_tri_unitRight hA
  obtain ⟨hs, cs, ps, hSs, hTs, Es⟩ := exists_tri_swap hA
  obtain ⟨-, htwist, -⟩ := hA.2
  have e₁ := planesReadObj_one hA
  obtain ⟨G, hG⟩ := exists_generatorCells (isCocontinuousMultilinear_tensor hA) e₁
    (planesReadObj_two hA) (planesReadObj_three hA)
    (η := planesReadHom 𝔸 unitMap.toHom) (m := planesReadHom 𝔸 mulMap.toHom)
    (l := planesReadHom 𝔸 mulLeftMap.toHom) (r := planesReadHom 𝔸 mulRightMap.toHom)
    (a := planesReadHom 𝔸 unitLeftMap.toHom) (b := planesReadHom 𝔸 unitRightMap.toHom)
    (s := planesReadHom 𝔸 swapMap.toHom) (readHom_id (diskData 𝔸))
    (arr_unitMap hA)
    ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex mulLeftMap mulMap hSl))
    ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex mulRightMap mulMap hSr))
    ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex unitLeftMap mulMap hSa))
    ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex unitRightMap mulMap hSb))
    ((tri_readComp_congr (diskData 𝔸) _).trans (tri_compositeSimplex swapMap mulMap hSs))
    (heq_readPath_homotopySimplex assocIsotopy _ _ planesAssocPath (fun _ => rfl) hTl)
    (heq_readPath_homotopySimplex _ _ _ planesLeftUnitPath (fun _ => rfl) hTa)
    (heq_readPath_homotopySimplex _ _ _ planesRightUnitPath (fun _ => rfl) hTb)
    (heq_readPath_homotopySimplex braidIsotopy _ _ mulSwapPath (fun _ => rfl) hTs)
    El Ea Eb Es
  exact exists_stripCells_of_read (diskData 𝔸) (hP := isDiskFamily_planes.{w}) e₁
    (planesReadObj_two hA) (arr_mulMap hA)
    (isEquivalence_tripleCoords (planesReadObj_three hA)) hθ
    (isEquivalence_readProjections hA.1)
    (fun j => exists_pair_factor (planesReadObj_two hA) e₁ _ j fun i hi =>
      eq_of_index_readProjection hA.1 j i hi)
    (exists_triple_factor (planesReadObj_three hA) e₁ _ fun i hi =>
      eq_of_index_readProjection hA.1 (1 : Fin 3) i hi)
    G hG fun q hq => heq_readPath_homotopySimplex rotationIsotopy _ _ q hq htwist

end FactorizationHomology.Bridge

end
