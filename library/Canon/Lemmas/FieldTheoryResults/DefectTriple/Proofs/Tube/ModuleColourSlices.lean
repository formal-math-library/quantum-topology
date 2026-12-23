/-
The module colour times cubes is the marked slices, among unions of pieces.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.TaggedPieces
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Tube.FamilyTransformations
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.ModuleCubesCollars
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.TubeCube
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Biproduct.PairsNerve
import Canon.Lemmas.ChainFactorization.ModuleInclusion

/-!
# The module colour and the marked slices

A union of `d`-cubes times the interval of the module is a union of tubes, and as marked slices
it is a union of marked cubes.  The inclusion of the tubes in the cubes is natural, since maps
of `d`-cubes do not move the normal coordinates, and has a homotopy inverse.  So the two maps to
unions of pieces are naturally equivalent over pointed finite sets.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §4.3.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.sliceCubes h`: marked slices as unions of marked cubes.
* `FieldTheoryResults.DefectTriple.areNaturallyEquivalentOver_moduleInclusion`: the equivalence.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Topology SSet
  InfinityCat InfinityCat.OperadicNerve FactorizationHomology ChainFactorization
open ChainFactorization.SliceExtension
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (h : d < n)

/-! ### One piece -/

/-- The piece of a half open cube in the marked cube. -/
def markedAtomToCube (m : Bool) (hm : m = true) :
    atomOf h m ⟶ DefectPiece.cube d n true false :=
  eqToHom (congrArg (atomOf h) hm) ≫ tubeToCube h

/-- The marked cube in the piece of a half open cube. -/
def cubeToMarkedAtom (m : Bool) (hm : m = true) :
    DefectPiece.cube d n true false ⟶ atomOf h m :=
  cubeToTube h ≫ eqToHom (congrArg (atomOf h) hm.symm)

/-- The piece through the cube is joined to the identity. -/
theorem joined_markedAtomToCube_comp (m : Bool) (hm : m = true) :
    Joined (markedAtomToCube h m hm ≫ cubeToMarkedAtom h m hm) (𝟙 _) := by
  subst hm
  simpa [markedAtomToCube, cubeToMarkedAtom] using joined_tubeToCube_comp_cubeToTube h

/-- The cube through the piece is joined to the identity. -/
theorem joined_cubeToMarkedAtom_comp (m : Bool) (hm : m = true) :
    Joined (cubeToMarkedAtom h m hm ≫ markedAtomToCube h m hm) (𝟙 _) := by
  subst hm
  simpa [markedAtomToCube, cubeToMarkedAtom] using joined_cubeToTube_comp_tubeToCube h

/-- A map of the `d`-cube, on the marked cube. -/
def sliceAtom (τ : RectMap d) :
    DefectPiece.cube d n true false ⟶ DefectPiece.cube d n true false :=
  ⟨Emb1.ofRect (extendHalf (consRect RectMap.one τ)), isAdmissible_ofRect_extendHalf _⟩

/-- The pieces in the cubes are natural for maps of the `d`-cube. -/
theorem atomHom_comp_markedAtomToCube (m m' : Bool) (hm : m = true) (hm' : m' = true)
    (ρ : AtomMap d m m') (τ : RectMap d) (hρ : ρ.1 = consRect RectMap.one τ) :
    atomHom h m m' ρ ≫ markedAtomToCube h m' hm' =
      markedAtomToCube h m hm ≫ sliceAtom τ := by
  subst hm hm'
  simp only [markedAtomToCube, eqToHom_refl, Category.id_comp]
  refine Subtype.ext (Emb1.ext (ContinuousMap.ext fun p =>
    Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (Subtype.ext ?_))
      (ContinuousMap.ext fun q => ?_))
  · change (extendHalf ρ.1).affine (coord p) = (extendHalf (consRect RectMap.one τ)).affine _
    rw [hρ]
    rfl
  · obtain ⟨p, t⟩ := q
    change 1 * 1 * (extendHalf ρ.1).twist (t : ℝ) =
      (extendHalf (consRect RectMap.one τ)).twist (t : ℝ) * (1 * 1)
    rw [hρ, one_mul, one_mul, mul_one]

/-- The first coordinates of the extended map, and the others unmoved. -/
theorem extendHalf_consRect_one_affine (τ : RectMap d) (y : Cube n) :
    (extendHalf (consRect RectMap.one τ)).affine (y : Fin n → ℝ) =
      (cubeJoin (τ.apply (cubeRestrict h.le y)) y : Fin n → ℝ) := by
  funext i
  change _ = (pad (τ.affine (restrict h.le (y : Fin n → ℝ))) + rest d n (y : Fin n → ℝ) :
    Fin n → ℝ) i
  rw [Pi.add_apply, pad_apply, rest_apply]
  simp only [RectMap.affine, scale_extendHalf, shift_extendHalf]
  split_ifs with hi
  · simp only [consRect, RectMap.scale, RectMap.shift, Fin.cons_succ]
    simp [SliceExtension.restrict_apply]
  · simp [consRect, RectMap.scale, RectMap.one]

/-- The matrices of the extended map. -/
theorem twist_extendHalf_consRect_one (τ : RectMap d) (t : ℝ) :
    (extendHalf (consRect RectMap.one τ)).twist t = extendGL h.le (τ.twist t) := by
  refine Units.ext (ContinuousLinearMap.ext fun v => funext fun i => ?_)
  change _ = (pad ((τ.twist t : GLn d).1 (restrict h.le v)) + rest d n v : Fin n → ℝ) i
  rw [Pi.add_apply, pad_apply, rest_apply, twist_eq_diagExp, diagExp_apply, twist_eq_diagExp,
    scale_extendHalf]
  split_ifs with hi
  · simp only [consRect, RectMap.scale, Fin.cons_succ]
    simp [SliceExtension.restrict_apply]
  · simp [consRect, RectMap.scale, RectMap.one]

/-- Marked slices as unions of marked cubes. -/
abbrev sliceCubes : CubeObj d ⥤ DefectUnion d n :=
  (sliceEmbedding h.le ⋙ TaggedCubes.untagged d n) ⋙ TaggedCubes.toPieces d n

/-- A map of unions of `d`-cubes on one marked cube. -/
theorem sliceCubes_map_apply {b b' : CubeObj d} (g : b ⟶ b') (c : Fin b.down) :
    ((sliceCubes h).map g).1 c = ⟨rectTarget g.1 c, sliceAtom (rectPart g.1 g.2 c)⟩ := by
  refine (TaggedCubes.piecesData_eq
    ((TaggedCubes.untagged d n).map ((sliceEmbedding h.le).map g)) c (rectTarget g.1 c)
    ((TaggedCubes.oneHomEquiv true false true false).symm (sliceAtom (rectPart g.1 g.2 c)))
      ?_).trans
    rfl
  refine Subtype.ext (Subtype.ext (Emb1.ext (ContinuousMap.ext fun p => ?_)
    (ContinuousMap.ext fun q => ?_)))
  · obtain ⟨u, y⟩ := p
    change (rectTarget g.1 c, (extendHalf (consRect RectMap.one (rectPart g.1 g.2 c))).apply y) =
      ((g.1.map (c, cubeRestrict h.le y)).1, cubeJoin (g.1.map (c, cubeRestrict h.le y)).2 y)
    rw [map_eq_rectPart g.1 g.2]
    exact Prod.ext rfl (Subtype.ext (extendHalf_consRect_one_affine h _ y))
  · obtain ⟨⟨u, y⟩, t⟩ := q
    change 1 * (extendHalf (consRect RectMap.one (rectPart g.1 g.2 c))).twist (t : ℝ) =
      extendGL h.le (g.1.path ((c, cubeRestrict h.le y), t)) * 1
    rw [one_mul, mul_one, twist_extendHalf_consRect_one h,
      g.2.2 c _ _ (map_eq_rectPart g.1 g.2 c) (cubeRestrict h.le y) t]

/-- The slices as unions of cubes keep embeddings disjoint. -/
theorem keepsDisjoint_sliceCubes :
    KeepsDisjoint (CubeObj.points d) (FormalUnion.points (DefectPiece.points d n)) (sliceCubes h) :=
  keepsDisjoint_comp_functor (keepsDisjoint_comp_functor (keepsDisjoint_sliceEmbedding h.le)
    TaggedCubes.keepsDisjoint_untagged) TaggedCubes.keepsDisjoint_toPieces

/-- The slices as unions of cubes are continuous. -/
theorem continuous_sliceCubes_map (b b' : CubeObj d) :
    Continuous fun g : b ⟶ b' => (sliceCubes h).map g :=
  (TaggedCubes.continuous_toPieces_map _ _).comp
    ((TaggedCubes.continuous_untagged_map _ _).comp (continuous_sliceEmbedding_map h.le _ _))

/-! ### Unions -/

section Union

variable (a : HalfCubes 0) (hm : ∀ i, a.marked i = true) [Subsingleton (Fin a.card)]

include hm

/-- Marked intervals times cubes, in the marked slices. -/
def unionToCubes (b : CubeObj d) :
    (collarUnions h).obj (pairObj a b) ⟶ (sliceCubes h).obj b :=
  ⟨fun w => ⟨(finProdFinEquiv.symm w).2, markedAtomToCube h _ (hm _)⟩, fun p q e => by
    obtain ⟨w, x⟩ := p
    obtain ⟨w', x'⟩ := q
    obtain rfl : w = w' := finProdFinEquiv.symm.injective
      (Prod.ext (Subsingleton.elim _ _) (congrArg Sigma.fst e))
    exact congrArg (Sigma.mk w)
      ((markedAtomToCube h _ (hm _)).1.injective_map (eq_of_heq (Sigma.mk.inj e).2))⟩

/-- The marked slices in marked intervals times cubes. -/
def cubesToUnion (i₀ : Fin a.card) (b : CubeObj d) :
    (sliceCubes h).obj b ⟶ (collarUnions h).obj (pairObj a b) :=
  ⟨fun c => ⟨finProdFinEquiv (i₀, c), cubeToMarkedAtom h _ (hm _)⟩, fun p q e => by
    obtain ⟨c, x⟩ := p
    obtain ⟨c', x'⟩ := q
    obtain rfl : c = c' := congrArg Prod.snd (finProdFinEquiv.injective (congrArg Sigma.fst e))
    exact congrArg (Sigma.mk c)
      ((cubeToMarkedAtom h _ (hm _)).1.injective_map (eq_of_heq (Sigma.mk.inj e).2))⟩

/-- The inclusion in the slices is natural. -/
theorem map_comp_unionToCubes {b b' : CubeObj d} (g : b ⟶ b') :
    (collarUnions h).map (pairMap (𝟙 a) g) ≫ unionToCubes h a hm b' =
      unionToCubes h a hm b ≫ (sliceCubes h).map g := by
  refine Subtype.ext (funext fun w => ?_)
  let c := (finProdFinEquiv.symm w).2
  have ht : (finProdFinEquiv.symm (HalfCubes.target (pairMap (𝟙 a) g) w)).2 =
      rectTarget g.1 c := by
    refine (congrArg (fun t => (finProdFinEquiv.symm t).2) (target_pairMap _ _ w)).trans ?_
    exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply _)
  have hρ : HalfCubes.part (pairMap (𝟙 a) g) w = consRect RectMap.one (rectPart g.1 g.2 c) :=
    (part_pairMap _ _ w).trans (congrArg (consRect · _) (HalfCubes.part_id a _))
  have hR := congrArg (fun x : Σ j : Fin b'.down,
      (DefectPiece.cube d n true false ⟶ DefectPiece.cube d n true false) =>
    (⟨x.1, markedAtomToCube h _ (hm (finProdFinEquiv.symm w).1) ≫ x.2⟩ :
      Σ j : Fin b'.down, (atomOf h (a.marked (finProdFinEquiv.symm w).1) ⟶
        DefectPiece.cube d n true false))) (sliceCubes_map_apply h g c)
  refine Eq.trans ?_ hR.symm
  exact congrArg₂ (fun j φ => (⟨j, φ⟩ : Σ j : Fin b'.down,
      (atomOf h (a.marked (finProdFinEquiv.symm w).1) ⟶ DefectPiece.cube d n true false))) ht
    (atomHom_comp_markedAtomToCube h _ _ (hm _) (hm _) (atomPart (pairMap (𝟙 a) g) w) _ hρ)

/-- Marked intervals times cubes through the slices are joined to the identity. -/
theorem joined_unionToCubes_comp (i₀ : Fin a.card) (b : CubeObj d) :
    Joined (unionToCubes h a hm b ≫ cubesToUnion h a hm i₀ b) (𝟙 _) := by
  refine FormalUnion.joined_id_of_atoms (fun f => DefectPiece.injective_map f) _
    (fun w => markedAtomToCube h _ (hm (finProdFinEquiv.symm w).1) ≫ cubeToMarkedAtom h _ (hm _))
    (fun w => ?_) fun w => joined_markedAtomToCube_comp h _ _
  have key : ∀ w' : Fin (a.card * b.down), w' = w →
      (⟨w', markedAtomToCube h _ (hm (finProdFinEquiv.symm w).1) ≫
          cubeToMarkedAtom h _ (hm (finProdFinEquiv.symm w').1)⟩ :
        Σ w', (atomOf h ((pairObj a b).marked w) ⟶ atomOf h ((pairObj a b).marked w'))) =
        ⟨w, markedAtomToCube h _ (hm (finProdFinEquiv.symm w).1) ≫
          cubeToMarkedAtom h _ (hm (finProdFinEquiv.symm w).1)⟩ := by
    rintro _ rfl
    rfl
  refine Eq.trans ?_ (key (finProdFinEquiv (i₀, (finProdFinEquiv.symm w).2))
    ((congrArg finProdFinEquiv (show (i₀, (finProdFinEquiv.symm w).2) =
      finProdFinEquiv.symm w from
      Prod.ext (Subsingleton.elim _ _) rfl)).trans (finProdFinEquiv.apply_symm_apply w)))
  rfl

/-- The slices through marked intervals times cubes are joined to the identity. -/
theorem joined_cubesToUnion_comp (i₀ : Fin a.card) (b : CubeObj d) :
    Joined (cubesToUnion h a hm i₀ b ≫ unionToCubes h a hm b) (𝟙 _) := by
  refine FormalUnion.joined_id_of_atoms (fun f => DefectPiece.injective_map f) _
    (fun c => cubeToMarkedAtom h _ (hm (finProdFinEquiv.symm (finProdFinEquiv (i₀, c))).1) ≫
      markedAtomToCube h _ (hm _))
    (fun c => ?_) fun c => joined_cubeToMarkedAtom_comp h _ _
  exact congrArg₂ (fun j φ => (⟨j, φ⟩ : Σ j : Fin b.down,
      (DefectPiece.cube d n true false ⟶ DefectPiece.cube d n true false)))
    (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i₀, c))) rfl

end Union

/-! ### Families -/

/-- Conjugating by a renaming keeps being joined to the identity. -/
theorem joined_conj_eqToHom {A : Type*} [Category A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)]
    {ι : Type*} (O : ι → A) {j k : ι} (e : j = k) {φ : O k ⟶ O k}
    (hφ : Joined φ (𝟙 _)) :
    Joined (eqToHom (congrArg O e) ≫ φ ≫ eqToHom (congrArg O e.symm)) (𝟙 (O j)) := by
  subst e
  simpa using hφ

section Families

variable (X : Fam (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)))
  (hm : ∀ x i, (X.2 x).marked i = true) [∀ x, Subsingleton (Fin (X.2 x).card)]
  [Subsingleton (Fin X.1)]

/-- Families times one family of marked intervals, as tubes. -/
abbrev tubeFamilies : CubeObj.Families d ⥤
    Fam (FormalUnion.points (DefectPiece.points d n))
      (FormalUnion.continuous_comp DefectPiece.continuous_comp) :=
  (intervalCubes d).fixLeft (hD := HalfCubes.continuous_comp (d := d)) X ⋙
    familyFunctor (keepsDisjoint_collarUnions h)

/-- The tubes in the marked slices, on families. -/
def tubesToCubes : tubeFamilies h X ⟶ familyFunctor (keepsDisjoint_sliceCubes h) where
  app Y := ⟨fun z => Sum.inr ⟨(finProdFinEquiv.symm z).2,
      unionToCubes h _ (hm (finProdFinEquiv.symm z).1) _⟩,
    fun _ _ f _ => FormalUnion.injective_map f, fun z z' _ _ _ hne e e' => absurd
      (finProdFinEquiv.symm.injective (Prod.ext (Subsingleton.elim _ _)
        ((congrArg Sigma.fst (Sum.inr.inj e)).trans
          (congrArg Sigma.fst (Sum.inr.inj e')).symm))) hne⟩
  naturality Y Y' G := by
    refine Subtype.ext (funext fun z => ?_)
    rcases hG : G.1 (finProdFinEquiv.symm z).2 with u | ⟨b, g⟩
    · have hs : (intervalCubes d).slot (hE := HalfCubes.continuous_comp (d := d)) (𝟙 X) G
          (finProdFinEquiv.symm z) = Sum.inl PUnit.unit := by
        have h₁ : (𝟙 X : X ⟶ X).1 (finProdFinEquiv.symm z).1 = Sum.inr ⟨_, 𝟙 _⟩ := rfl
        simp [PairingData.slot, h₁, hG]
      have hF : ((tubeFamilies h X).map G).1 z = Sum.inl PUnit.unit :=
        (congrArg (componentMap (X := (intervalCubes d).famObj X Y)
          (Y := (intervalCubes d).famObj X Y') (i := z) (collarUnions h)) hs).trans rfl
      exact (congrArg (Fam.compComponent · _) hF).trans
        (Fam.compComponent_inr_of_eq_inl _ (congrArg (componentMap _) hG)).symm
    · have hF := congrArg (componentMap (U' := FormalUnion.points (DefectPiece.points d n))
          (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
          (X := (intervalCubes d).famObj (hE := HalfCubes.continuous_comp (d := d)) X Y)
          (Y := (intervalCubes d).famObj X Y') (i := z) (collarUnions h))
        ((intervalCubes d).slot_of_eq
        (hE := HalfCubes.continuous_comp (d := d)) (F := 𝟙 X) (q := finProdFinEquiv.symm z)
        rfl hG)
      refine (congrArg (Fam.compComponent · _) hF).trans (Eq.trans ?_
        (Fam.compComponent_inr_of_eq_inr _ (congrArg (componentMap _) hG)).symm)
      let x := (finProdFinEquiv.symm z).1
      let A := (collarUnions h).obj (pairObj (X.2 x) (Y.2 (finProdFinEquiv.symm z).2))
      have key : ∀ (w : Fin X.1 × Fin Y'.1) (hw : (x, b) = w),
          (⟨w.2, (collarUnions h).map (pairMap (𝟙 (X.2 x)) g ≫
            eqToHom (congrArg ((intervalCubes d).member X Y') hw)) ≫
              unionToCubes h _ (hm w.1) _⟩ :
            Σ j, (A ⟶ (sliceCubes h).obj (Y'.2 j))) =
            ⟨b, unionToCubes h _ (hm x) _ ≫ (sliceCubes h).map g⟩ := by
        rintro _ rfl
        refine congrArg (Sigma.mk b) ?_
        exact (congrArg (fun φ => (collarUnions h).map φ ≫ _) (Category.comp_id _)).trans
          (map_comp_unionToCubes h _ (hm x) g)
      exact congrArg Sum.inr (key _ (finProdFinEquiv.symm_apply_apply (x, b)).symm)

/-- The tubes are the slices up to homotopy, on families. -/
theorem exists_inverse_tubesToCubes (x₀ : Fin X.1) (i₀ : ∀ x, Fin (X.2 x).card)
    (Y : CubeObj.Families d) :
    ∃ θ, Joined ((tubesToCubes h X hm).app Y ≫ θ) (𝟙 _) ∧
      Joined (θ ≫ (tubesToCubes h X hm).app Y) (𝟙 _) := by
  let O : Fin Y.1 → DefectUnion d n := fun j => (sliceCubes h).obj (Y.2 j)
  let v := fun z : Fin (X.1 * Y.1) => cubesToUnion h _ (hm (finProdFinEquiv.symm z).1)
    (i₀ _) (Y.2 (finProdFinEquiv.symm z).2)
  have hj : ∀ j : Fin Y.1, j = (finProdFinEquiv.symm (finProdFinEquiv (x₀, j))).2 := fun j =>
    (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (x₀, j))).symm
  let θ : (familyFunctor (keepsDisjoint_sliceCubes h)).obj Y ⟶ (tubeFamilies h X).obj Y :=
    ⟨fun j => Sum.inr ⟨finProdFinEquiv (x₀, j), eqToHom (congrArg O (hj j)) ≫ v _⟩,
      fun _ _ f _ => FormalUnion.injective_map f, fun j j' _ _ _ hne e e' => absurd
        (congrArg Prod.snd (finProdFinEquiv.injective
          ((congrArg Sigma.fst (Sum.inr.inj e)).trans (congrArg Sigma.fst (Sum.inr.inj e')).symm)))
        hne⟩
  refine ⟨θ, joined_id_of_members FormalUnion.injective_map _
    (fun z => unionToCubes h _ (hm (finProdFinEquiv.symm z).1) _ ≫ v z) (fun z => ?_)
    fun z => joined_unionToCubes_comp h _ _ _ _, joined_id_of_members FormalUnion.injective_map _
    (fun j => eqToHom (congrArg O (hj j)) ≫ (v (finProdFinEquiv (x₀, j)) ≫
      unionToCubes h _ (hm _) _) ≫ eqToHom (congrArg O (hj j).symm)) (fun j => ?_)
    fun j => joined_conj_eqToHom O (hj j) (joined_cubesToUnion_comp h _ _ _ _)⟩
  · refine (Fam.compComponent_inr_of_eq_inr (G := θ.1) _ rfl).trans (congrArg Sum.inr ?_)
    have key : ∀ (z' : Fin (X.1 * Y.1)) (_ : z' = z)
        (e : (finProdFinEquiv.symm z).2 = (finProdFinEquiv.symm z').2),
        (⟨z', unionToCubes h _ (hm (finProdFinEquiv.symm z).1) _ ≫
            eqToHom (congrArg O e) ≫ v z'⟩ :
          Σ z', (((tubeFamilies h X).obj Y).2 z ⟶ ((tubeFamilies h X).obj Y).2 z')) =
          ⟨z, unionToCubes h _ (hm (finProdFinEquiv.symm z).1) _ ≫ v z⟩ := by
      rintro _ rfl e
      exact congrArg (Sigma.mk _) (congrArg _ (Category.id_comp _))
    exact key _ ((congrArg finProdFinEquiv (show (x₀, (finProdFinEquiv.symm z).2) =
      finProdFinEquiv.symm z from Prod.ext (Subsingleton.elim _ _) rfl)).trans
        (finProdFinEquiv.apply_symm_apply z)) (hj _)
  · refine (Fam.compComponent_inr_of_eq_inr (G := ((tubesToCubes h X hm).app Y).1) _ rfl).trans
      (congrArg Sum.inr ?_)
    have key : ∀ (k : Fin Y.1) (e : j = k) (φ : O j ⟶ O k),
        (⟨k, φ⟩ : Σ k, (O j ⟶ O k)) = ⟨j, φ ≫ eqToHom (congrArg O e.symm)⟩ := by
      rintro _ rfl φ
      exact congrArg (Sigma.mk _) (Category.comp_id φ).symm
    refine (key _ (hj j) _).trans (congrArg (Sigma.mk j) ?_)
    exact (congrArg (· ≫ _) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)

end Families

/-- **The module colour times cubes is the marked slices as marked cubes**, over pointed finite
sets, for every lift of the classes of operations. -/
theorem areNaturallyEquivalentOver_moduleInclusion
    {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    (hΛ : Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses)
    (hP : ((Λ ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
          operadicNerveMap (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
            (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h)) ≫ proj _ _ =
      smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d)) :
    AreNaturallyEquivalentOver (proj (FormalUnion.points (DefectPiece.points d n))
        (FormalUnion.continuous_comp DefectPiece.continuous_comp))
      (moduleInclusion (cubeFamilies.{1} d : SSet.{1}) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
        (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
          operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h))
      ((cubesAsNerve d).hom ≫
        operadicNerveMap (keepsDisjoint_sliceCubes h) (continuous_sliceCubes_map h)) := by
  let X := HalfIntervals.intervals ModuleFamily.module.{1}
  let v := Λ.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1})
  have hv : family v = X := by
    have e : (HalfIntervals.toClasses).app (op ⦋0⦌) v =
        (nerveMap HalfIntervals.intervalClasses).app (op ⦋0⦌)
          (nerveEquiv.symm ModuleFamily.module.{1}) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm ModuleFamily.module.{1})) hΛ
    exact congrArg (fun Z => CategoryTheory.Quotient.as (Z.obj 0)) e
  have hs : ∀ x : Fin X.1, Subsingleton
      {p : Fin ModuleFamily.module.{1}.points.1 // ModuleFamily.module.{1}.index p = x} :=
    fun _ => ⟨fun p q => Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)⟩
  have : ∀ x, Subsingleton (Fin (X.2 x).card) :=
    fun x => @Equiv.subsingleton _ _ (HalfIntervals.memberEquiv _ x).symm (hs x)
  have : Subsingleton (Fin X.1) := inferInstanceAs (Subsingleton (Fin 1))
  have hm : ∀ x i, (X.2 x).marked i = true := fun x i =>
    (HalfIntervals.marked_iff (X := ModuleFamily.module.{1}) ⟨x, i⟩).2 (Set.mem_univ _)
  let i₀ : ∀ x, Fin (X.2 x).card := fun x =>
    HalfIntervals.memberEquiv _ x ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
  have hcont : IsContinuousOnHoms (tubeFamilies h X (d := d)) := fun Y Y' =>
    (continuous_familyFunctor_map (hC := HalfCubes.continuous_comp (d := d))
      (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h) _ _).comp
      ((intervalCubes d).isContinuousOnHoms_fixLeft (hC' := CubeObj.continuous_comp (n := d))
        (hD := HalfCubes.continuous_comp (d := d)) X Y Y')
  have hL : moduleInclusion (cubeFamilies.{1} d : SSet.{1}) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) ≫
      (intervalCubes d).nerveProd (hE := HalfCubes.continuous_comp (d := d)) ≫
        operadicNerveMap (keepsDisjoint_collarUnions h) (continuous_collarUnions_map h) =
      (cubesAsNerve d).hom ≫ famNerveMap hcont := by
    have e : moduleInclusion (cubeFamilies.{1} d : SSet.{1}) ≫ (Λ ⊗ₘ (cubesAsNerve d).hom) =
        (cubesAsNerve d).hom ≫ lift (SSet.const v) (𝟙 _) := by
      rw [moduleInclusion, lift_map, comp_lift, Category.id_comp, Category.comp_id]
      exact congrArg (lift · _) ((const_comp _ _).trans (comp_const _ v).symm)
    rw [← Category.assoc, e, Category.assoc, ← Category.assoc (lift _ _),
      (intervalCubes d).lift_const_comp_nerveProd, operadicNerveMap_eq_famNerveMap]
    refine congrArg ((cubesAsNerve d).hom ≫ ·) ?_
    have hE : (intervalCubes d).fixLeft (hC' := CubeObj.continuous_comp (n := d))
        (hD := HalfCubes.continuous_comp (d := d)) (family v) ⋙
          familyFunctor (keepsDisjoint_collarUnions h) = tubeFamilies h X :=
      congrArg (fun Z => (intervalCubes d).fixLeft Z ⋙
        familyFunctor (keepsDisjoint_collarUnions h)) hv
    exact famNerveMap_comp _ _ (hE.symm ▸ hcont) |>.trans (famNerveMap_congr hE _ _)
  have hb : famNerveMap hcont ≫ proj _ _ =
      proj (CubeObj.points d) (CubeObj.continuous_comp (n := d)) := by
    refine (cancel_epi (cubesAsNerve d).hom).1 ?_
    rw [← Category.assoc, ← hL, Category.assoc, hP, moduleInclusion_comp_smashProj,
      ← FurtherNotions.CubeUnions.iso_inv_comp_proj, Iso.hom_inv_id_assoc]
  rw [hL, operadicNerveMap_eq_famNerveMap (keepsDisjoint_sliceCubes h)
    (continuous_sliceCubes_map h)]
  refine CatTransfer.areNaturallyEquivalentOver_comp_left _
    (areNaturallyEquivalentOver_famNerveMap_of_joined (Φ := 𝟭 FinPtd.{1}) hcont
      (continuous_familyFunctor_map (hC := CubeObj.continuous_comp (n := d))
        (hC' := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        (keepsDisjoint_sliceCubes h) (fun b b' => continuous_sliceCubes_map h b b'))
      (tubesToCubes h X hm) (by rwa [indexMap_id, Category.comp_id])
      (by
        rw [indexMap_id, Category.comp_id]
        exact operadicNerveMap_comp_proj (keepsDisjoint_sliceCubes h)
          (continuous_sliceCubes_map h))
      (fun Y => ?_) fun Y => exists_inverse_tubesToCubes h X hm ⟨0, Nat.one_pos⟩ i₀ Y)
  have hY : X.1 * Y.1 = Y.1 := one_mul Y.1
  refine (proj_app_edge_of_index ((tubesToCubes h X hm).app Y) hY fun z =>
    congrArg some (Fin.ext ?_)).trans ?_
  · have hx := (finProdFinEquiv.symm z).1.isLt
    have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply z)
    rw [finProdFinEquiv_apply_val] at e
    change ((finProdFinEquiv.symm z).2 : ℕ) = z.val
    have h0 : ((finProdFinEquiv.symm z).1 : ℕ) = 0 := Nat.lt_one_iff.1 hx
    rw [h0, mul_zero, add_zero] at e
    exact e
  · exact congrArg (fun k => ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} k))) hY

end FieldTheoryResults.DefectTriple

end
