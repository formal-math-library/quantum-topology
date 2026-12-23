import Canon.CobordismLurie.RecursiveAdjoints
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.DoubleNerveBicategory
import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.BarExtension
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Weights of morphisms of bar constructions

A map of a 2-fold Segal space to the double nerve of a partially ordered monoid gives every
1-morphism a weight. Composition multiplies weights and 2-morphisms increase them, so an
adjunction gives inequalities between the weights of the two 1-morphisms. For bar constructions
of the naturals the label of a cell is such a weight, and it vanishes on a cell with an adjoint.

## Main results

* `CobordismLurie.not_admitsAdjointsRec_one_of_weight`
* `CobordismLurie.not_admitsAdjointsRec_two_barGamma_two_extension`
* `CobordismLurie.not_admitsAdjointsRec_three_barGamma_three_extension`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismLurie

section Weight

variable {M : Type u} [Monoid M] [Preorder M] {Y : NUpleSimplicialSpace.{u} (1 + 1)}
  (φ : Y ⟶ doubleNerveSpace M)

/-- The entry between two vertices of the chain attached to a simplex. -/
noncomputable def mapEntry {N : ℕ} {v : Fin (N + 1) → Y.Obj}
    (w : (simplexSpace (n := 0 + 1) Y v).Obj) (i j : Fin (N + 1)) : M :=
  ((show Fin 1 →o MonoidChain M N from objMap ((curryMap φ).app (op ⦋N⦌))
    (objMap (hoPullbackFunctor.fst _ _ : simplexSpace (n := 0 + 1) Y v ⟶ _) w)) 0).1 i j

/-- An edge of a simplex has the entry between its end points. -/
theorem mapEntry_simplexMap {s t : LabelledSimplex Y.Obj} (e : s ⟶ t)
    (w : (simplexSpace (n := 0 + 1) Y t.vert).Obj) (i j : Fin (s.len + 1)) :
    mapEntry φ (objMap (simplexMap (n := 0 + 1) Y e) w) i j =
      mapEntry φ w (LabelledSimplex.pos e i) (LabelledSimplex.pos e j) := by
  have h : simplexMap (n := 0 + 1) Y e ≫ hoPullbackFunctor.fst _ _ ≫ (curryMap φ).app (op ⦋s.len⦌) =
      hoPullbackFunctor.fst _ _ ≫ (curryMap φ).app (op ⦋t.len⦌) ≫
        (doubleNerveSpace M).curry.map e.1.op :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (curryMap φ).app (op ⦋s.len⦌)) (hoPullbackFunctor.map_fst _ _ _ _ _)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (hoPullbackFunctor.fst _ _ ≫ ·) ((curryMap φ).naturality e.1.op))))
  have h' := congrArg (fun ψ : simplexSpace (n := 0 + 1) Y t.vert ⟶ _ => objMap ψ w) h
  exact congrArg (fun z : Fin 1 →o MonoidChain M s.len => (z 0).1 i j) h'

variable {hY : IsNFoldSegal Y} {a b c : HomotopyBicategory Y hY}

/-- The weight of a 1-morphism is the entry of its edge. -/
theorem nerveElement_homSpaceMap_arrow (f : HomotopyBicategory.Hom a b) :
    nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj b.obj)
        (HomotopyBicategory.Hom.arrow f)) =
      mapEntry φ (FirstHoCat.obj f) 0 1 := by
  have h : homSpaceMap (n := 0 + 1) φ a.obj b.obj ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (curryMap φ).app (op ⦋1⦌) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  exact congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1)
    (congrArg (fun ψ : Y.homSpace a.obj b.obj ⟶ _ =>
      objMap ψ (HomotopyBicategory.Hom.arrow f)) h)

/-- An edge of an object of the diagram has the entry between its end points as weight. -/
theorem nerveElement_homSpaceMap_arrow_pr {x y : HomotopyBicategory Y hY}
    {t : LabelledSimplex Y.Obj} (d : LabelledSimplex.pair x.obj y.obj ⟶ t)
    (w : level (simplexDiagram hY).toFunctor t) :
    nerveElement (objMap (homSpaceMap (n := 0 + 1) φ x.obj y.obj)
        (HomotopyBicategory.Hom.arrow (a := x) (b := y)
      ((pr (simplexDiagram hY).toFunctor d).obj w))) =
      mapEntry φ w.obj (LabelledSimplex.pos d 0) (LabelledSimplex.pos d 1) :=
  (nerveElement_homSpaceMap_arrow φ _).trans
    ((congrArg (fun z => mapEntry φ z 0 1) (obj_pr d w)).trans (mapEntry_simplexMap φ d w.obj 0 1))

/-- A 2-morphism increases the weight. -/
theorem nerveElement_homSpaceMap_le {f g : a ⟶ b} (α : f ⟶ g) :
    nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj b.obj)
        (HomotopyBicategory.Hom.arrow f)) ≤
      nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj b.obj)
          (HomotopyBicategory.Hom.arrow g)) := by
  obtain ⟨x⟩ := nonempty_cell_of_hom α
  exact nerveElement_le_of_homSpace
    (objMap (homSpaceMap (n := 0) (homSpaceMap (n := 0 + 1) φ a.obj b.obj) _ _) x)

/-- The weight of a composite is the product of the weights. -/
theorem nerveElement_homSpaceMap_comp (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) (f : a ⟶ b)
    (g : b ⟶ c) :
    nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj c.obj)
        (HomotopyBicategory.Hom.arrow (f ≫ g))) =
      nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj b.obj)
          (HomotopyBicategory.Hom.arrow f)) *
        nerveElement (objMap (homSpaceMap (n := 0 + 1) φ b.obj c.obj)
            (HomotopyBicategory.Hom.arrow g)) := by
  have := (isSegalDiagram_simplexDiagram hY).isEquivalence_pairFunctor a.obj b.obj c.obj
  let E :=
    (IsSegalDiagram.pairFunctor (simplexDiagram hY).toFunctor a.obj b.obj c.obj).asEquivalence
  let t := E.inverse.obj (f, g)
  let e := E.counitIso.app (f, g)
  have hf := (nerveElement_homSpaceMap_arrow_pr φ (edge₀₁ a.obj b.obj c.obj) t).symm.trans
    (hanti _ (nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj b.obj)
        (HomotopyBicategory.Hom.arrow f)))
      (nerveElement_homSpaceMap_le φ e.hom.1) (nerveElement_homSpaceMap_le φ e.inv.1))
  have hg := (nerveElement_homSpaceMap_arrow_pr φ (edge₁₂ a.obj b.obj c.obj) t).symm.trans
    (hanti _ (nerveElement (objMap (homSpaceMap (n := 0 + 1) φ b.obj c.obj)
        (HomotopyBicategory.Hom.arrow g)))
      (nerveElement_homSpaceMap_le φ e.hom.2) (nerveElement_homSpaceMap_le φ e.inv.2))
  rw [← hf, ← hg]
  refine (nerveElement_homSpaceMap_arrow_pr φ (edge₀₂ a.obj b.obj c.obj) t).trans ?_
  exact (MonoidChain.apply_mul_apply _ (Fin.zero_le 1) (Fin.le_last _)).symm

/-- The weight of an identity is the unit. -/
theorem nerveElement_homSpaceMap_id (a : HomotopyBicategory Y hY) :
    nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a.obj a.obj)
        (HomotopyBicategory.Hom.arrow (𝟙 a))) = 1 := by
  rw [HomotopyBicategory.arrow_id, objMap_homSpaceMap_idHom]
  exact nerveElement_idHom _

/-- An arrow with a weight that has no adjoint among the weights excludes adjoints. -/
theorem not_admitsAdjointsRec_one_of_weight (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y)
    (hY : IsNFoldSegal Y) (a : Y.Obj) (e : (homSpace (n := 0 + 1) Y a a).Obj)
    (he : ∀ y : M, ¬ (1 ≤ nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a a) e) * y ∧
      y * nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a a) e) ≤ 1)) :
    ¬ AdmitsAdjointsRec 1 Y hY := by
  intro h
  let x : HomotopyBicategory Y hY := ⟨a⟩
  obtain ⟨-, r, ⟨A⟩⟩ := h x x (HomotopyBicategory.homMk e)
  have h₁ := nerveElement_homSpaceMap_le φ A.unit
  have h₂ := nerveElement_homSpaceMap_le φ A.counit
  rw [nerveElement_homSpaceMap_id, nerveElement_homSpaceMap_comp φ hanti] at h₁ h₂
  exact he _ ⟨h₁, h₂⟩

/-- When the level of the objects is a point, every cell in the level of the 1-morphisms is a
loop, with the entry of its chain as weight. -/
theorem exists_nerveElement_homSpaceMap_eq (h0 : Subsingleton ((Y.zeroSlice _⦋0⦌) _⦋0⦌))
    (w : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (a : Y.Obj) :
    ∃ e : (homSpace (n := 0 + 1) Y a a).Obj,
      nerveElement (objMap (homSpaceMap (n := 0 + 1) φ a a) e) =
        ((show Fin 1 →o MonoidChain M 1 from
          (φ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) w) 0).1 0 1 := by
  refine ⟨mapSpace.point Y.zeroSlice w (h0.elim _ _) (h0.elim _ _), ?_⟩
  have h : homSpaceMap (n := 0 + 1) φ a a ≫ hoPullbackFunctor.fst _ _ =
      hoPullbackFunctor.fst _ _ ≫ (curryMap φ).app (op ⦋1⦌) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  have hw : objMap (hoPullbackFunctor.fst _ _ : homSpace (n := 0 + 1) Y a a ⟶ _)
      (mapSpace.point Y.zeroSlice w (x := Y.objZero a) (y := Y.objZero a) (h0.elim _ _)
        (h0.elim _ _)) = w :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const w))
  refine (congrArg (fun z : Fin 1 →o MonoidChain M 1 => (z 0).1 0 1)
    (congrArg (fun ψ : homSpace (n := 0 + 1) Y a a ⟶ _ => objMap ψ _) h)).trans ?_
  exact congrArg (fun z => ((show Fin 1 →o MonoidChain M 1 from
    (φ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) z) 0).1 0 1) hw

end Weight

section Bar

variable {A : Type u} [AddCommMonoid A]

/-- The labels of the boxes of full extent in all directions but one, as a chain. -/
def boxChain {k : ℕ} {m : Fin k → SimplexCategory} (f : boxSubmonoid A m) (j : Fin k) :
    MonoidChain (Multiplicative A) (m j).len :=
  ⟨fun i i' => Multiplicative.ofAdd
      (f.1 (Function.update (fun _ => 0) j i) (Function.update (fun _ => Fin.last _) j i')),
    fun i i' h => congrArg Multiplicative.ofAdd (f.2.1 _ _ ⟨j, by simpa using h⟩),
    fun i i' l h h' => by
      refine (congrArg Multiplicative.ofAdd ?_).trans (congrArg Multiplicative.ofAdd
        (f.2.2 j _ _ i' (by simpa using h) (by simpa using h')).symm)
      simp [Function.update_idem]⟩

/-- The chains are natural in operators that fix the corners of the other directions. -/
theorem boxChain_comap_apply {k : ℕ} {m m' : Fin k → SimplexCategory} (θ : m ⟶ m')
    (f : boxSubmonoid A m') (j : Fin k)
    (h0 : ∀ i, i ≠ j → (θ i).toOrderHom 0 = 0)
    (h1 : ∀ i, i ≠ j → (θ i).toOrderHom (Fin.last _) = Fin.last _) (x y : Fin ((m j).len + 1)) :
    (boxChain (boxSubmonoid.comap θ f) j).1 x y =
      (boxChain f j).1 ((θ j).toOrderHom x) ((θ j).toOrderHom y) := by
  have hu : ∀ (z : GridVertex m) (z' : GridVertex m'),
      (∀ i, i ≠ j → (θ i).toOrderHom (z i) = z' i) → ∀ t,
      GridVertex.map θ (Function.update z j t) =
        Function.update z' j ((θ j).toOrderHom t) := fun z z' hz t => by
    rw [GridVertex.map_update]
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp only [ne_eq, hi, not_false_eq_true, Function.update_of_ne]
      exact hz i hi
  exact congrArg Multiplicative.ofAdd (congrArg₂ f.1 (hu _ _ h0 x) (hu _ _ h1 y))

variable [Preorder A]

/-- The 2-morphisms and their composites in the double bar construction, as a map to the double
nerve. -/
def barTwoWeightMap :
    (((barGamma 2).obj (AddCommMonCat.of A) ⋙ extensionFunctor 2).obj (1 : ℕ)).curry _⦋1⦌ ⟶
      doubleNerveSpace (Multiplicative A) where
  app K := discrete.map (↾fun c => OrderHom.const (Fin ((K.unop 1).len + 1))
    (boxChain (m := (initFunctor 2).obj ((consFunctor 2).obj (⦋1⦌, K.unop)))
      ((show Fin 1 → boxSubmonoid A ((initFunctor 2).obj ((consFunctor 2).obj (⦋1⦌, K.unop)))
        from c) 0) 1))
  naturality K L θ := by
    refine (discrete.map_comp _ _).symm.trans (Eq.trans (congrArg discrete.map ?_)
      (discrete.map_comp _ _))
    ext c
    refine OrderHom.ext _ _ (funext fun t => Subtype.ext (funext fun x => funext fun y => ?_))
    refine boxChain_comap_apply ((initFunctor 2).map ((consFunctor 2).map
      (show (⦋1⦌, L.unop) ⟶ (⦋1⦌, K.unop) from (𝟙 ⦋1⦌, θ.unop)))) _ 1
          (fun i hi => ?_) (fun i hi => ?_) x y <;>
    · obtain rfl : i = 0 := by omega
      rfl

/-- The 3-morphisms and their composites in the triple bar construction, as a map to the double
nerve. -/
def barThreeWeightMap :
    ((((barGamma 3).obj (AddCommMonCat.of A) ⋙ extensionFunctor 3).obj (1 : ℕ)).curry _⦋1⦌).curry
      _⦋1⦌ ⟶ doubleNerveSpace (Multiplicative A) where
  app K := discrete.map (↾fun c => OrderHom.const (Fin ((K.unop 1).len + 1))
    (boxChain
      (m := (initFunctor 3).obj ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, K.unop))))
      ((show Fin 1 → boxSubmonoid A
        ((initFunctor 3).obj ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, K.unop))))
        from c) 0) 2))
  naturality K L θ := by
    refine (discrete.map_comp _ _).symm.trans (Eq.trans (congrArg discrete.map ?_)
      (discrete.map_comp _ _))
    ext c
    refine OrderHom.ext _ _ (funext fun t => Subtype.ext (funext fun x => funext fun y => ?_))
    refine boxChain_comap_apply ((initFunctor 3).map ((consFunctor 3).map
      (show (⦋1⦌, (consFunctor 2).obj (⦋1⦌, L.unop)) ⟶ (⦋1⦌, (consFunctor 2).obj (⦋1⦌, K.unop))
        from (𝟙 ⦋1⦌, (consFunctor 2).map (show (⦋1⦌, L.unop) ⟶ (⦋1⦌, K.unop) from
          (𝟙 ⦋1⦌, θ.unop)))))) _ 2 (fun i hi => ?_) (fun i hi => ?_) x y <;>
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals rfl

end Bar

section Criteria

/-- With one object and one 1-morphism there are adjoints for 1-morphisms. -/
theorem admitsAdjointsRec_one_of_subsingleton {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)}
    (hX : IsNFoldSegal X) (h0 : Subsingleton X.Obj)
    (h1 : ∀ a b : X.Obj, Subsingleton (X.homSpace a b).Obj) : AdmitsAdjointsRec 1 X hX := by
  intro a b f
  obtain rfl : a = b := congrArg HomotopyBicategory.mk (h0.elim a.obj b.obj)
  have hs : Subsingleton (a ⟶ a) := ⟨fun p q => by
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    exact congrArg HomotopyBicategory.homMk ((h1 _ _).elim p q)⟩
  obtain rfl := hs.elim f (𝟙 a)
  exact ⟨⟨_, ⟨Bicategory.Adjunction.id a⟩⟩, ⟨_, ⟨Bicategory.Adjunction.id a⟩⟩⟩

/-- The levels of the source of an isomorphism are as small as those of its target. -/
theorem subsingleton_obj_of_isIso {n : ℕ} {X Z : NUpleSimplicialSpace.{u} n} (ψ : X ⟶ Z) [IsIso ψ]
    {K : (Fin n → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ}
    (h : Subsingleton ((Z.obj K).obj j)) : Subsingleton ((X.obj K).obj j) :=
  ((isIso_iff_bijective ((ψ.app K).app j)).1 inferInstance).1.subsingleton

/-- A space isomorphic to one with a point as level of the objects and as level of the
1-morphisms has adjoints for 1-morphisms. -/
theorem admitsAdjointsRec_one_of_isIso_subsingleton {n : ℕ}
    {X Z : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X) (ψ : X ⟶ Z) [IsIso ψ]
    (h0 : ∀ j, Subsingleton (((Z.curry _⦋0⦌).obj (op (zeroIndex (n + 1)))).obj j))
    (h1 : ∀ j, Subsingleton (((Z.curry _⦋1⦌).obj (op (zeroIndex (n + 1)))).obj j)) :
    AdmitsAdjointsRec 1 X hX := by
  have hX0 : ∀ j, Subsingleton (((X.curry _⦋0⦌).obj (op (zeroIndex (n + 1)))).obj j) := fun j =>
    subsingleton_obj_of_isIso ψ (h0 j)
  have hX1 : ∀ j, Subsingleton (((X.curry _⦋1⦌).obj (op (zeroIndex (n + 1)))).obj j) := fun j =>
    subsingleton_obj_of_isIso ψ (h1 j)
  refine admitsAdjointsRec_one_of_subsingleton hX ?_ fun a b =>
    subsingleton_homSpace_obj X a b _ (hasConstantPaths_of_subsingleton hX0)
      ((NatTrans.mono_iff_mono_app _).2 fun j => (CategoryTheory.mono_iff_injective _).2
        fun s t _ => (hX1 j).elim s t) _
  have e : (consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)) = zeroIndex (n + 2) :=
    funext fun i => by induction i using Fin.cases <;> rfl
  change Subsingleton ((X.obj (op (zeroIndex (n + 2)))).obj (op ⦋0⦌))
  rw [← e]
  exact hX0 _

/-- A space of arrows over a point in a space isomorphic to `Z` is the level `1` of `Z`. -/
theorem isIso_fst_comp_curryMap {n : ℕ} {W Z : NUpleSimplicialSpace.{u} (n + 1)} (ψ : W ⟶ Z)
    [IsIso ψ] (h : ∀ K j, Subsingleton (((Z.curry _⦋0⦌).obj K).obj j)) (a b : W.Obj) :
    IsIso ((hoPullbackFunctor.fst _ _ : W.homSpace a b ⟶ _) ≫ (curryMap ψ).app (op ⦋1⦌)) := by
  have h1 : IsIso (hoPullbackFunctor.fst _ _ : W.homSpace a b ⟶ W.curry _⦋1⦌) :=
    isIso_fst_homSpace_of_subsingleton W (fun K j => subsingleton_obj_of_isIso ψ (h K j)) a b
  have h2 : IsIso ((curryMap ψ).app (op ⦋1⦌)) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun K =>
      inferInstanceAs (IsIso (ψ.app (op ((consFunctor n).obj (⦋1⦌, K.unop)))))
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- A weight without an adjoint in a space isomorphic to `Y` excludes adjoints in `Y`. -/
theorem not_admitsAdjointsRec_one_of_isIso_weight {M : Type u} [Monoid M] [Preorder M]
    (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) {Y Z : NUpleSimplicialSpace.{u} (1 + 1)}
    (hY : IsNFoldSegal Y) (χ : Y ⟶ Z) [IsIso χ] (μ : Z ⟶ doubleNerveSpace M)
    (h0 : Subsingleton ((Z.zeroSlice _⦋0⦌) _⦋0⦌)) (z : Z.Obj) (c : (Z.zeroSlice _⦋1⦌) _⦋0⦌)
    (hc : ∀ y : M, ¬ (1 ≤ ((show Fin 1 →o MonoidChain M 1 from
        (μ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) 0).1 0 1 * y ∧
      y * ((show Fin 1 →o MonoidChain M 1 from
        (μ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) 0).1 0 1 ≤ 1)) :
    ¬ AdmitsAdjointsRec 1 Y hY := by
  have hs : Subsingleton ((Y.zeroSlice _⦋0⦌) _⦋0⦌) := subsingleton_obj_of_isIso χ h0
  obtain ⟨e, he⟩ := exists_nerveElement_homSpaceMap_eq (χ ≫ μ) hs
    (((inv χ).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c)
    (objMap (inv χ) z)
  refine not_admitsAdjointsRec_one_of_weight (χ ≫ μ) hanti hY (objMap (inv χ) z) e fun y => ?_
  have hc' : (χ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
      (((inv χ).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) = c :=
    congrArg (fun t : Z ⟶ Z => (t.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
      (op ⦋0⦌) c) (IsIso.inv_hom_id χ)
  rw [he.trans (congrArg (fun w => ((show Fin 1 →o MonoidChain M 1 from
    (μ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) w) 0).1 0 1) hc')]
  exact hc y

/-- A weight without an adjoint among the 2-morphisms excludes adjoints for 2-morphisms. -/
theorem not_admitsAdjointsRec_two_of_isIso_weight {M : Type u} [Monoid M] [Preorder M]
    (hanti : ∀ x y : M, x ≤ y → y ≤ x → x = y) {W Z : NUpleSimplicialSpace.{u} (1 + 1 + 1)}
    (hW : IsNFoldSegal W) (ψ : W ⟶ Z) [IsIso ψ]
    (hZ : ∀ K j, Subsingleton (((Z.curry _⦋0⦌).obj K).obj j)) (z : Z.Obj)
    (μ : Z.curry _⦋1⦌ ⟶ doubleNerveSpace M)
    (h0 : Subsingleton (((Z.curry _⦋1⦌).zeroSlice _⦋0⦌) _⦋0⦌)) (z' : (Z.curry _⦋1⦌).Obj)
    (c : ((Z.curry _⦋1⦌).zeroSlice _⦋1⦌) _⦋0⦌)
    (hc : ∀ y : M, ¬ (1 ≤ ((show Fin 1 →o MonoidChain M 1 from
        (μ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) 0).1 0 1 * y ∧
      y * ((show Fin 1 →o MonoidChain M 1 from
        (μ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌) c) 0).1 0 1 ≤ 1)) :
    ¬ AdmitsAdjointsRec 2 W hW := fun h => by
  have := isIso_fst_comp_curryMap ψ hZ (objMap (inv ψ) z) (objMap (inv ψ) z)
  exact @not_admitsAdjointsRec_one_of_isIso_weight _ _ _ hanti _ _ (hW.homSpace _ _) _ this
    μ h0 z' c hc (h (objMap (inv ψ) z) (objMap (inv ψ) z))

end Criteria

section Examples

/-- The label `1` has no adjoint label. -/
theorem not_adjoint_ofAdd_one (x : Multiplicative ℕ) (hx : x = Multiplicative.ofAdd 1)
    (y : Multiplicative ℕ) : ¬ (1 ≤ x * y ∧ y * x ≤ 1) := by
  subst hx
  intro h
  have h2 : Multiplicative.toAdd y + 1 ≤ 0 := h.2
  omega

/-- The double bar construction of the naturals does not admit adjoints for 2-morphisms. -/
theorem not_admitsAdjointsRec_two_barGamma_two_extension
    (h : IsNFoldSegal
      (((barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 2).obj (1 : ℕ))) :
    ¬ AdmitsAdjointsRec 2
      (((barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 2).obj (1 : ℕ)) h := fun hr => by
  let X := ((barGamma 2).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 2).obj (1 : ℕ)
  let o : X.Obj := fun _ => 0
  let ψ : homSpace (n := 1 + 1) X o o ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_of_subsingleton X
    (fun _ _ => barGamma.subsingleton_obj (A := ℕ) (k := 2) 1 (i := 0) rfl) o o
  let m := (initFunctor 2).obj ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
  have hm : m = fun _ => ⦋1⦌ := funext fun i => by fin_cases i <;> rfl
  obtain ⟨f, hf⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ) hm).2 1
  refine not_admitsAdjointsRec_one_of_isIso_weight (fun _ _ => le_antisymm) (h.homSpace o o) ψ
    barTwoWeightMap (barGamma.subsingleton_obj (A := ℕ) (k := 2) 1 (i := 1) rfl) (fun _ => 0)
    (fun _ => f : Fin 1 → boxSubmonoid ℕ m) (not_adjoint_ofAdd_one _ ?_) (hr o o)
  refine congrArg Multiplicative.ofAdd (Eq.trans ?_ hf)
  exact congrArg₂ f.1 (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl)

/-- The triple bar construction of the naturals admits adjoints for 2-morphisms. -/
theorem admitsAdjointsRec_two_barGamma_three_extension
    (h : IsNFoldSegal
      (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ))) :
    AdmitsAdjointsRec 2
      (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ)) h := fun a b => by
  let X := ((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ)
  let ψ : homSpace (n := 2 + 1) X a b ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_of_subsingleton X
    (fun _ _ => barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 0) rfl) a b
  exact admitsAdjointsRec_one_of_isIso_subsingleton (n := 1) (h.homSpace a b) ψ
    (fun _ => barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 1) rfl)
    (fun _ => barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 2) rfl)

/-- The triple bar construction of the naturals does not admit adjoints for 3-morphisms. -/
theorem not_admitsAdjointsRec_three_barGamma_three_extension
    (h : IsNFoldSegal
      (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ))) :
    ¬ AdmitsAdjointsRec 3
      (((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ)) h := fun hr => by
  let X := ((barGamma 3).obj (AddCommMonCat.of ℕ) ⋙ extensionFunctor 3).obj (1 : ℕ)
  let o : X.Obj := fun _ => 0
  let ψ : homSpace (n := 2 + 1) X o o ⟶ X.curry _⦋1⦌ := hoPullbackFunctor.fst _ _
  have : IsIso ψ := isIso_fst_homSpace_of_subsingleton X
    (fun _ _ => barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 0) rfl) o o
  let m := (initFunctor 3).obj ((consFunctor 3).obj
    (⦋1⦌, (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1))))
  have hm : m = fun _ => ⦋1⦌ := funext fun i => by fin_cases i <;> rfl
  obtain ⟨f, hf⟩ := (boxSubmonoid.eval_corner_bijective (A := ℕ) hm).2 1
  refine not_admitsAdjointsRec_two_of_isIso_weight (fun _ _ => le_antisymm) (h.homSpace o o) ψ
    (fun _ _ => barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 1) rfl) (fun _ => 0)
    barThreeWeightMap (barGamma.subsingleton_obj (A := ℕ) (k := 3) 1 (i := 2) rfl) (fun _ => 0)
    (fun _ => f : Fin 1 → boxSubmonoid ℕ m) (not_adjoint_ofAdd_one _ ?_) (hr o o)
  refine congrArg Multiplicative.ofAdd (Eq.trans ?_ hf)
  exact congrArg₂ f.1 (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl)

end Examples

end CobordismLurie
