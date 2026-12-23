/-
Functors to a sub-category and functors whose values lie in it.
-/
import Canon.PrTensor.FramedFieldTheory

/-!
# Values in a sub-category

A sub-category of a symmetric monoidal higher category that is given by some of its cells of low
dimension and contains all the others is a part of the `Γ`-object: the cells all of whose faces of
these dimensions are among the given ones. A field theory takes its values in the sub-category up
to equivalence exactly when its strict model is a map to this part.

* `Checks.ValuesInPart.part`, `Checks.ValuesInPart.partInclusion`: the part with given cells.
* `Checks.ValuesInPart.exists_comp_partInclusion_iff`: which maps come from the part.
* `Checks.ValuesInPart.hasRigidValues_iff`: values in `RigidTens` and functors to `RigidTens`.
* `Checks.ValuesInPart.hasValuesIn_iff`: the same for a sub-4-category of `BrTens`.
-/

universe v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open PrTensor PrTensor.BrTensPresentation TensorCat.TCPresentation

namespace Checks.ValuesInPart

variable {n : ℕ} {R F : SegalGamma ⥤ NUpleSimplicialSpace.{v} n} {J : Type}
  {s : J → SegalGamma × (Fin n → SimplexCategory)ᵒᵖ}
  (S : ∀ j, Set (((R.obj (s j).1).obj (s j).2) _⦋0⦌))

/-- The simplices of a level of `R` all of whose faces of the shapes `s j` lie in the sets `S j`. -/
def cells (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) : ((R.obj m).obj K).Subcomplex where
  obj q := {x | ∀ (j : J) (φ : m ⟶ (s j).1) (κ : K ⟶ (s j).2) (v : q ⟶ op ⦋0⦌),
    ((R.map φ).app (s j).2).app _ (((R.obj m).map κ).app _ (((R.obj m).obj K).map v x)) ∈ S j}
  map f x hx j φ κ v := by
    have := hx j φ κ (f ≫ v)
    rwa [Functor.map_comp] at this

/-- The operations of a level keep these simplices. -/
theorem range_map_le (m : SegalGamma) {K K' : (Fin n → SimplexCategory)ᵒᵖ} (κ : K ⟶ K') :
    SSet.Subcomplex.range ((cells S m K).ι ≫ (R.obj m).map κ) ≤ cells S m K' := by
  rintro q _ ⟨⟨x, hx⟩, rfl⟩ j φ κ' v
  have e := hx j φ (κ ≫ κ') v
  rw [Functor.map_comp] at e
  change ((R.map φ).app _).app _ (((R.obj m).map κ').app _
    (((R.obj m).obj K').map v (((R.obj m).map κ).app q x))) ∈ S j
  simpa using e

/-- The maps of `Γ` keep these simplices. -/
theorem range_app_le {m m' : SegalGamma} (φ : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((cells S m K).ι ≫ (R.map φ).app K) ≤ cells S m' K := by
  rintro q _ ⟨⟨x, hx⟩, rfl⟩ j φ' κ v
  have e := hx j (φ ≫ φ') κ v
  rw [Functor.map_comp] at e
  have h : ((R.obj m').map κ).app q (((R.map φ).app K).app q x) =
      ((R.map φ).app (s j).2).app q (((R.obj m).map κ).app q x) :=
    congrArg (fun f => f.app q x) ((R.map φ).naturality κ).symm
  change ((R.map φ').app _).app _ (((R.obj m').map κ).app _
    (((R.obj m').obj K).map v (((R.map φ).app K).app q x))) ∈ S j
  simpa [h] using e

/-- The part of `R` with given cells of the shapes `s j` and all cells over these. -/
def part : SegalGamma ⥤ NUpleSimplicialSpace.{v} n where
  obj m :=
    { obj := fun K => (cells S m K : SSet)
      map := fun κ => SSet.Subcomplex.lift _ (range_map_le S m κ)
      map_id := fun K => by
        rw [← cancel_mono (cells S m K).ι, SSet.Subcomplex.lift_ι]
        simp
      map_comp := fun κ κ' => by
        rw [← cancel_mono (cells S m _).ι]
        simp }
  map φ :=
    { app := fun K => SSet.Subcomplex.lift _ (range_app_le S φ K)
      naturality := fun K K' κ => by
        rw [← cancel_mono (cells S _ _).ι]
        simp }
  map_id m := by
    ext K : 2
    rw [← cancel_mono (cells S _ _).ι]
    simp
  map_comp φ φ' := by
    ext K : 2
    rw [← cancel_mono (cells S _ _).ι]
    simp

/-- The inclusion of the part. -/
def partInclusion : part S ⟶ R where
  app m := { app := fun K => (cells S m K).ι, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- A map that sends the cells of the shapes `s j` into the sets `S j` sends every cell into the
part. -/
theorem range_le_cells {T : F ⟶ R}
    (h : ∀ j (c : ((F.obj (s j).1).obj (s j).2) _⦋0⦌), ((T.app _).app _).app (op ⦋0⦌) c ∈ S j)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Subcomplex.range ((T.app m).app K) ≤ cells S m K := by
  rintro q _ ⟨x, rfl⟩ j φ κ v
  have e := h j (((F.map φ).app _).app _ (((F.obj m).map κ).app _ (((F.obj m).obj K).map v x)))
  have h₁ : ((T.app (s j).1).app (s j).2).app (op ⦋0⦌)
      (((F.map φ).app _).app _ (((F.obj m).map κ).app _ (((F.obj m).obj K).map v x))) =
      ((R.map φ).app (s j).2).app _ (((T.app m).app (s j).2).app _
        (((F.obj m).map κ).app _ (((F.obj m).obj K).map v x))) :=
    congrArg (fun f : F.obj m ⟶ R.obj (s j).1 => (f.app (s j).2).app (op ⦋0⦌)
      (((F.obj m).map κ).app _ (((F.obj m).obj K).map v x))) (T.naturality φ)
  have h₂ : ((T.app m).app (s j).2).app (op ⦋0⦌)
      (((F.obj m).map κ).app _ (((F.obj m).obj K).map v x)) =
      ((R.obj m).map κ).app _ (((T.app m).app K).app _ (((F.obj m).obj K).map v x)) :=
    congrArg (fun f => f.app (op ⦋0⦌) (((F.obj m).obj K).map v x)) ((T.app m).naturality κ)
  have h₃ : ((T.app m).app K).app (op ⦋0⦌) (((F.obj m).obj K).map v x) =
      ((R.obj m).obj K).map v (((T.app m).app K).app q x) :=
    congrArg (fun f => f x) (((T.app m).app K).naturality v)
  rwa [h₁, h₂, h₃] at e

/-- **Maps to the part.** A map to `R` comes from the part exactly when it sends the cells of the
shapes `s j` into the sets `S j`. -/
theorem exists_comp_partInclusion_iff (T : F ⟶ R) :
    (∃ T' : F ⟶ part S, T' ≫ partInclusion S = T) ↔
      ∀ j (c : ((F.obj (s j).1).obj (s j).2) _⦋0⦌), ((T.app _).app _).app (op ⦋0⦌) c ∈ S j := by
  refine ⟨?_, fun h => ⟨{
    app := fun m => {
      app := fun K => SSet.Subcomplex.lift _ (range_le_cells S h m K)
      naturality := fun K K' κ => ?_ }
    naturality := fun m m' φ => ?_ }, rfl⟩⟩
  · rintro ⟨T', rfl⟩ j c
    change (((T'.app (s j).1).app (s j).2).app (op ⦋0⦌) c).1 ∈ S j
    simpa using (((T'.app (s j).1).app (s j).2).app (op ⦋0⦌) c).2 j (𝟙 _) (𝟙 _) (𝟙 _)
  · exact (cancel_mono (cells S m K').ι).1 ((T.app m).naturality κ)
  · ext K : 2
    exact (cancel_mono (cells S m' K).ι).1 (congrArg (fun f => f.app K) (T.naturality φ))

/-- A map comes from at most one map to the part. -/
theorem partInclusion_injective {T T' : F ⟶ part S}
    (h : T ≫ partInclusion S = T' ≫ partInclusion S) : T = T' := by
  ext m K : 4
  exact (cancel_mono (cells S m K).ι).1 (congrArg (fun f => (f.app m).app K) h)

variable {k : Type u} [Field k]

/-- The shapes of the objects and of the 1-morphisms of a symmetric monoidal 3-category. -/
def shapes : Bool → SegalGamma × (Fin 3 → SimplexCategory)ᵒᵖ
  | false => ((1 : ℕ), op (zeroIndex 3))
  | true => ((1 : ℕ), op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))

/-- The objects and 1-morphisms of the resolution of `A` that lie in `RigidTens`. -/
def rigidCells {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3} (P : TensPresentation k A) :
    ∀ j, Set ((((symmMonoidalFun.resolution A).obj (shapes j).1).obj (shapes j).2) _⦋0⦌)
  | false => {x | ∃ C : TensCat k, IsCpRigid k C.carrier ∧
      IsEquivalentObj ((symmMonoidalFun.resolution A).obj (1 : ℕ)) x
        (objMap ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)) (P.obj C))}
  | true => {x | ∃ (C D : TensCat k) (M : BimodCatB C D),
      IsCpRigid k C.carrier ∧ IsCpRigid k D.carrier ∧ HasEnoughCompactProjectives k M.carrier ∧
      IsEquivalentObj ((arrowsFunctor 2).obj ((symmMonoidalFun.resolution A).obj (1 : ℕ))) x
        (objMap ((arrowsFunctor 2).map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one M)))}

/-- **Values in `RigidTens`.** A field theory has its values in `RigidTens` up to equivalence
exactly when its strict model is a map to the part of the resolution whose objects and 1-morphisms
are those of `RigidTens` and which has all 2-morphisms and 3-morphisms between these. -/
theorem hasRigidValues_iff {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
    (P : TensPresentation k A) (Z : (symmMonoidalFun F A).Obj) :
    P.HasRigidValues Z ↔ ∃ Z' : F ⟶ part (rigidCells P),
      Z' ≫ partInclusion (rigidCells P) = symmMonoidalFun.strictify Z := by
  rw [exists_comp_partInclusion_iff, Bool.forall_bool]
  exact Iff.rfl

/-- The shapes of the objects and of the 1-, 2- and 3-morphisms of a symmetric monoidal
4-category. -/
def shapesFour : Fin 4 → SegalGamma × (Fin 4 → SimplexCategory)ᵒᵖ
  | 0 => ((1 : ℕ), op (zeroIndex 4))
  | 1 => ((1 : ℕ), op ((consFunctor 3).obj (⦋1⦌, zeroIndex 3)))
  | 2 => ((1 : ℕ), op ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌, zeroIndex 2))))
  | 3 => ((1 : ℕ), op ((consFunctor 3).obj (⦋1⦌, (consFunctor 2).obj (⦋1⦌,
      (consFunctor 1).obj (⦋1⦌, zeroIndex 1)))))

/-- The cells of the resolution of `A` of dimension at most 3 that lie in the sub-4-category `S`. -/
def subCells {S₀ : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensPresentation S₀ A) (S : SubBrTens k) :
    ∀ j, Set ((((symmMonoidalFun.resolution A).obj (shapesFour j).1).obj (shapesFour j).2) _⦋0⦌)
  | 0 => {x | ∃ X : S₀.Obj, S.obj X.1 ∧
      IsEquivalentObj ((symmMonoidalFun.resolution A).obj (1 : ℕ)) x
        (objMap ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)) (P.obj X))}
  | 1 => {x | ∃ (X Y : S₀.Obj) (C : S₀.One X Y), S.one C.1 ∧
      IsEquivalentObj ((arrowsFunctor 3).obj ((symmMonoidalFun.resolution A).obj (1 : ℕ))) x
        (objMap ((arrowsFunctor 3).map ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
          (objMap (homSpaceArrow (A.obj (1 : ℕ)) _ _) (P.one C)))}
  | 2 => {x | ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M : S₀.Two C D), S.two M.1 ∧
      IsEquivalentObj ((arrowsFunctor 3 ⋙ arrowsFunctor 2).obj
          ((symmMonoidalFun.resolution A).obj (1 : ℕ))) x
        (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2).map
            ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
          (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (P.two M)))}
  | 3 => {x | ∃ (X Y : S₀.Obj) (C D : S₀.One X Y) (M N : S₀.Two C D) (f : S₀.Three M N),
      S.three f.1 ∧
      IsEquivalentObj ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj
          ((symmMonoidalFun.resolution A).obj (1 : ℕ))) x
        (objMap ((arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).map
            ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)))
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (P.three f)))}

/-- **Values in a sub-4-category.** A field theory has its values in the sub-4-category `S` up to
equivalence exactly when its strict model is a map to the part of the resolution whose cells of
dimension at most 3 are those of `S` and which has all 4-morphisms between these. -/
theorem hasValuesIn_iff {S₀ : SubBrTens k} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
    (P : BrTensPresentation S₀ A) (S : SubBrTens k) (Z : (symmMonoidalFun F A).Obj) :
    P.HasValuesIn S Z ↔ ∃ Z' : F ⟶ part (subCells P S),
      Z' ≫ partInclusion (subCells P S) = symmMonoidalFun.strictify Z := by
  rw [exists_comp_partInclusion_iff]
  exact ⟨fun h j => match j with
    | 0 => h.1
    | 1 => h.2.1
    | 2 => h.2.2.1
    | 3 => h.2.2.2, fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

end Checks.ValuesInPart
