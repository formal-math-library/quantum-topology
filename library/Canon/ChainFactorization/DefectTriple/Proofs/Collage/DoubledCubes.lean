/-
The doubled module colour with a split cube in place of the tube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.CollarBesideTube
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.DefectNerve
import Canon.ChainFactorization.DefectTriple.Proofs.Collage.PieceUnionNerve
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyHomEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.JoinedEdges
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.ModuleCubesCollars
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Tube.TubeCube

/-!
# A collar and a split cube over a collar and a tube

Families of single half open cubes stand for families of collars and tubes.  Over a family of an
open and a half open cube lies the family of the collar and the split marked cube.  Morphisms to
the open cube, to the half open cube and merging both are read there as a projection to the
collar, a projection to the split cube followed by any map into the tube, and the merge followed
by a map of the union into the tube.

See more: Lurie, *Higher algebra*, Proposition 4.2.4.2; Ayala–Francis–Tanaka, *Factorization
homology of stratified spaces*, Proposition 4.8.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.splitAtomFamily`, `FieldTheoryResults.DefectTriple.splitAtomsHom`: the family
  above.
* `FieldTheoryResults.DefectTriple.isCoCartesianEdge_splitAtomsHom_collar`,
  `exists_splitAtomsHom_tube`, `exists_splitAtomsHom_merge`: the three morphisms.
-/

open CategoryTheory Topology Set Simplicial Opposite SSet FactorizationHomology ChainFactorization
open InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d n : ℕ} (h : d < n)

/-! ### Pieces -/

/-- One cube, half open or not. -/
abbrev halfOne (b : Bool) : HalfCubes d :=
  ⟨1, fun _ => b⟩

/-- The piece of a half open cube, split: a split marked cube, or the collar. -/
def splitAtom (b : Bool) : DefectPiece d n :=
  Bool.rec (DefectPiece.collarPiece h) (DefectPiece.cube d n true true) b

/-- The maps of a split marked cube into the tube are nonempty. -/
theorem nonempty_splitCubeToTube : Nonempty (DefectPiece.cube d n true true ⟶ tubePiece h) :=
  haveI := contractibleSpace_splitCubeToTube h
  PathConnectedSpace.nonempty

/-- A split piece in the piece of a half open cube. -/
def splitAtomHom (b : Bool) : splitAtom h b ⟶ atomOf h b :=
  Bool.rec (motive := fun b => splitAtom h b ⟶ atomOf h b) (𝟙 (DefectPiece.collarPiece h))
    (nonempty_splitCubeToTube h).some b

/-- A split piece in the union of the collar and the split cube. -/
def splitAtomIncl (b : Bool) : onePiece (splitAtom h b) ⟶ collarAndCube h :=
  Bool.rec (motive := fun b => onePiece (splitAtom h b) ⟶ collarAndCube h) (inclCollar h)
    (inclSplitCube h) b

/-- A morphism of single cubes is one map of pieces. -/
theorem collarUnions_map_halfOne {b b' : Bool} (f : halfOne (d := d) b ⟶ halfOne b') :
    ∃ ρ : AtomMap d b b', (collarUnions h).map f = onePieceHom (atomHom h b b' ρ) :=
  ⟨⟨HalfCubes.part f (0 : Fin 1), fun hb => ⟨HalfCubes.marked_target f (c := (0 : Fin 1)) hb,
      HalfCubes.part_end f (c := (0 : Fin 1)) hb⟩⟩, Subtype.ext (funext fun c => by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact sigma_atomHom_ext h (halfOne b')
      (Subsingleton.elim (α := Fin 1) (HalfCubes.target f (0 : Fin 1)) 0)
      (atomPart f (0 : Fin 1)) ⟨_, _⟩ rfl)⟩

/-- A morphism of unions of one piece is one map of pieces. -/
theorem exists_eq_onePieceHom {X Y : DefectPiece d n} (u : onePiece X ⟶ onePiece Y) :
    ∃ v, u = onePieceHom v :=
  ⟨(u.1 0).2, Subtype.ext (funext fun c => by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    exact Sigma.ext (Subsingleton.elim (α := Fin 1) _ _) HEq.rfl)⟩

/-- The identity on one piece. -/
theorem onePieceHom_id (X : DefectPiece d n) : onePieceHom (𝟙 X) = 𝟙 (onePiece X) :=
  Subtype.ext (funext fun c => by
    obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
    rfl)

/-- The maps of the collar into the collar are joined to the identity. -/
theorem joined_atomHom_false (ρ : AtomMap d false false) :
    Joined (atomHom h false false ρ) (𝟙 (DefectPiece.collarPiece h)) := by
  let γ : I → AtomMap d false false := fun t =>
    ⟨RectMap.lerp RectMap.one ρ.1 t, fun hf => absurd hf Bool.false_ne_true⟩
  have hγ : Continuous γ := (RectMap.continuous_lerp _ _).subtype_mk _
  have h₁ : atomHom h false false (γ 1) = atomHom h false false ρ :=
    congrArg (atomHom h false false) (Subtype.ext (RectMap.lerp_one _ _))
  have h₀ : atomHom h false false (γ 0) = 𝟙 _ :=
    atomHom_one h false (γ 0) (RectMap.lerp_zero _ _)
  exact Joined.symm ⟨⟨⟨fun t => atomHom h false false (γ t),
    (continuous_atomHom h false false).comp hγ⟩, h₀, h₁⟩⟩

/-- A morphism of the open cube, read on the collar, is invertible up to paths. -/
theorem exists_inverse_splitAtom {b : Bool} (hb : b = false)
    (f : halfOne (d := d) b ⟶ halfOne false) :
    ∃ v : onePiece (DefectPiece.collarPiece h) ⟶ onePiece (splitAtom h b),
      Joined ((onePieceHom (splitAtomHom h b) ≫ (collarUnions h).map f) ≫ v) (𝟙 _) ∧
        Joined (v ≫ onePieceHom (splitAtomHom h b) ≫ (collarUnions h).map f) (𝟙 _) := by
  subst hb
  obtain ⟨ρ, hρ⟩ := collarUnions_map_halfOne h f
  have hj := (joined_atomHom_false h ρ).map (continuous_onePieceHom _ _)
  rw [onePieceHom_id] at hj
  have e : onePieceHom (splitAtomHom h false) ≫ (collarUnions h).map f =
      onePieceHom (atomHom h false false ρ) :=
    (congrArg₂ (fun v w => v ≫ w) (onePieceHom_id (DefectPiece.collarPiece h)) hρ).trans
      (Category.id_comp _)
  refine ⟨𝟙 _, ?_, ?_⟩
  · exact (congrArg (Joined · _) ((Category.comp_id _).trans e)).mpr hj
  · exact (congrArg (Joined · _) ((Category.id_comp _).trans e)).mpr hj

/-! ### Families -/

variable {m : ℕ} (b : Fin m → Bool)

/-- The family of single cubes with given marks. -/
abbrev halfOnes : HalfFamilies d :=
  Fam.ofFn _ _ fun z => halfOne (b z)

/-- The family of split pieces with given marks. -/
abbrev splitAtomFamily : DefectFamilies d n :=
  Fam.ofFn _ _ fun z => onePiece (splitAtom h (b z))

/-- The split pieces in the pieces of half open cubes, member by member. -/
def splitAtomsHom : splitAtomFamily h b ⟶ (defectFamilies h).obj (halfOnes b) :=
  memberwise (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    (S := fun z => onePiece (splitAtom h (b z))) (Y := (defectFamilies h).obj (halfOnes b))
    FormalUnion.injective_map fun z => onePieceHom (splitAtomHom h (b z))

/-- A kept member of a morphism of families of single cubes, read on the split pieces. -/
theorem splitAtomsHom_comp_apply {Y : HalfFamilies d} (G : halfOnes (d := d) b ⟶ Y) {z : Fin m}
    {j : Fin Y.1} {f : halfOne (b z) ⟶ Y.2 j} (hz : G.1 z = Sum.inr ⟨j, f⟩) :
    (splitAtomsHom h b ≫ (defectFamilies h).map G).1 z =
      Sum.inr ⟨j, onePieceHom (splitAtomHom h (b z)) ≫ (collarUnions h).map f⟩ :=
  Fam.compComponent_inr_of_eq_inr (X := splitAtomFamily h b)
    (Y := (defectFamilies h).obj (halfOnes b)) (G := ((defectFamilies h).map G).1) (j := z)
    (onePieceHom (splitAtomHom h (b z))) (congrArg (componentMap (collarUnions h)) hz)

/-- A dropped member of a morphism of families of single cubes. -/
theorem splitAtomsHom_comp_apply_none {Y : HalfFamilies d} (G : halfOnes (d := d) b ⟶ Y)
    {z : Fin m} (hz : G.1 z = Sum.inl PUnit.unit) :
    (splitAtomsHom h b ≫ (defectFamilies h).map G).1 z = Sum.inl PUnit.unit :=
  Fam.compComponent_inr_of_eq_inl (X := splitAtomFamily h b)
    (Y := (defectFamilies h).obj (halfOnes b)) (G := ((defectFamilies h).map G).1) (j := z)
    (onePieceHom (splitAtomHom h (b z))) (congrArg (componentMap (collarUnions h)) hz)

/-- A morphism of families of pieces that keeps one member, as that of the member. -/
theorem splitAtomsHom_comp_of_keeps {c : Bool} (G : halfOnes (d := d) b ⟶ Fam.ofFn _ _
      fun _ : Fin 1 => halfOne c) {z : Fin m} {f : halfOne (b z) ⟶ halfOne c}
    (hz : G.1 z = Sum.inr ⟨(0 : Fin 1), f⟩)
    (hne : ∀ z', z' ≠ z → G.1 z' = Sum.inl PUnit.unit) :
    splitAtomsHom h b ≫ (defectFamilies h).map G = Fam.memberHom (splitAtomFamily h b) z ≫
      singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp) _
        FormalUnion.injective_map (X := (onePiece (splitAtom h (b z)) : Objects _))
        (Y := (onePiece (atomOf h c) : Objects _))
        (onePieceHom (splitAtomHom h (b z)) ≫ (collarUnions h).map f) := by
  refine Subtype.ext (funext fun z' => ?_)
  by_cases hzz : z' = z
  · subst hzz
    refine (splitAtomsHom_comp_apply h b G hz).trans ?_
    refine Eq.trans ?_ ((congrArg (Fam.compComponent · _) (Fam.memberHom_apply_self
      (splitAtomFamily h b) z')).trans
        (Fam.compComponent_inr_of_eq_inr (𝟙 _) rfl)).symm
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (Category.id_comp _).symm)
  · exact (splitAtomsHom_comp_apply_none h b G (hne z' hzz)).trans
      (congrArg (Fam.compComponent · _)
        (Fam.memberHom_apply_of_ne (splitAtomFamily h b) hzz)).symm

/-- The projection to a member followed by a map with an inverse up to paths is coCartesian. -/
theorem isCoCartesianEdge_memberHom_comp {X : DefectFamilies d n} (z : Fin X.1)
    {Y : DefectUnion d n} (g : X.2 z ⟶ Y) {v : Y ⟶ X.2 z} (hgv : Joined (g ≫ v) (𝟙 _))
    (hvg : Joined (v ≫ g) (𝟙 _)) :
    IsCoCartesianEdge (defectProj d n) (edge (Fam.memberHom X z ≫
      singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp) _
        FormalUnion.injective_map (X := (X.2 z : Objects _)) (Y := (Y : Objects _)) g)) := by
  have hc := (isSymmetricMonoidal_defectProj d n).isCoCartesianFibration
  let s := singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
    (X := (X.2 z : Objects _)) (Y := (Y : Objects _)) g
  let s' := singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
    (X := (Y : Objects _)) (Y := (X.2 z : Objects _)) v
  have hs : Joined (s ≫ s') (𝟙 _) ∧ Joined (s' ≫ s) (𝟙 _) := by
    constructor
    · exact (congrArg (Joined (s ≫ s')) (singleHom_id (hC := FormalUnion.continuous_comp
        DefectPiece.continuous_comp) _ FormalUnion.injective_map (X.2 z : Objects _))).mp
        (hgv.map (continuous_singleHom (hC := FormalUnion.continuous_comp
          DefectPiece.continuous_comp) (FormalUnion.points (DefectPiece.points d n))
          FormalUnion.injective_map (X.2 z : Objects _) (X.2 z : Objects _)))
    · exact (congrArg (Joined (s' ≫ s)) (singleHom_id (hC := FormalUnion.continuous_comp
        DefectPiece.continuous_comp) _ FormalUnion.injective_map (Y : Objects _))).mp
        (hvg.map (continuous_singleHom (hC := FormalUnion.continuous_comp
          DefectPiece.continuous_comp) (FormalUnion.points (DefectPiece.points d n))
          FormalUnion.injective_map (Y : Objects _) (Y : Objects _)))
  have := hc.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory (defectNerve d n) := quasicategory_of_innerFibration (defectProj d n)
  refine δ_one_triangle (Fam.memberHom X z) s (Path.refl _) ▸
    IsCoCartesianEdge.long_of_triangle hc.1 _ ?_ ?_
  · rw [δ_two_triangle]
    exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor _ _)
      (Fam.isConstantOnEdges_indexFunctor _ _) (proj _ _) (fun _ _ => rfl) _
      (Fam.isStrictlyCoCartesian_memberHom _ _)
  · rw [δ_zero_triangle]
    have hinv := (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_of_joined s s' hs.1 hs.2)
    obtain ⟨Iv⟩ := hinv
    exact isCoCartesianEdge_of_invStruct (defectProj d n) ⟨Iv⟩

/-- **To the open cube**: the morphism is coCartesian from the split family. -/
theorem isCoCartesianEdge_splitAtomsHom_collar (G : halfOnes (d := d) b ⟶ Fam.ofFn _ _
      fun _ : Fin 1 => halfOne false) {z : Fin m} (hb : b z = false)
    (hz : Fam.Hom.index G z = some (0 : Fin 1))
    (hne : ∀ z', z' ≠ z → Fam.Hom.index G z' = none) :
    IsCoCartesianEdge (defectProj d n) (edge (splitAtomsHom h b ≫ (defectFamilies h).map G)) := by
  obtain ⟨f, hf⟩ := Fam.Hom.exists_of_index_eq_some G hz
  rw [splitAtomsHom_comp_of_keeps h b G hf fun z' hz' =>
    Fam.Hom.eq_inl_of_index_eq_none G (hne z' hz')]
  obtain ⟨v, hv₁, hv₂⟩ := exists_inverse_splitAtom h hb f
  exact isCoCartesianEdge_memberHom_comp (X := splitAtomFamily h b) z _ hv₁ hv₂

/-- The family of the split cube. -/
abbrev splitCubeFamily : DefectFamilies d n :=
  Fam.singleObj _ _ (onePiece (DefectPiece.cube d n true true))

/-- Maps of a split cube into the tube are joined, also when it is written as a split piece. -/
theorem joined_splitAtom_to_tube
    {c : Bool} (hc : c = true) (u v : onePiece (splitAtom h c) ⟶ onePiece (tubePiece h)) :
    Joined u v := by
  subst hc
  have := contractibleSpace_splitCubeToTube h
  obtain ⟨u', rfl⟩ := exists_eq_onePieceHom u
  obtain ⟨v', rfl⟩ := exists_eq_onePieceHom v
  exact (PathConnectedSpace.joined (X := DefectPiece.cube d n true true ⟶ tubePiece h) u' v').map
    (continuous_onePieceHom _ _)

/-- **To the half open cube**: the morphism is, up to a path, the projection to the split cube
followed by any map into the tube. -/
theorem exists_splitAtomsHom_tube
    (G : halfOnes (d := d) b ⟶ Fam.ofFn _ _ fun _ : Fin 1 => halfOne true) {z : Fin m}
    (hb : b z = true) (hz : Fam.Hom.index G z = some (0 : Fin 1))
    (hne : ∀ z', z' ≠ z → Fam.Hom.index G z' = none)
    (M : splitCubeFamily (d := d) (n := n) ⟶ Fam.singleObj _ _ (onePiece (tubePiece h)))
    (hM : Fam.Hom.index M (0 : Fin 1) = some (0 : Fin 1)) :
    ∃ π : splitAtomFamily h b ⟶ splitCubeFamily,
      IsCoCartesianEdge (defectProj d n) (edge π) ∧
      (∀ z', Fam.Hom.index π z' = if z' = z then some (0 : Fin 1) else none) ∧
      Joined (splitAtomsHom h b ≫ (defectFamilies h).map G) (π ≫ M) := by
  obtain ⟨f, hf⟩ := Fam.Hom.exists_of_index_eq_some G hz
  obtain ⟨u, hu⟩ := Fam.Hom.exists_of_index_eq_some M hM
  have e : onePiece (splitAtom h (b z)) = onePiece (DefectPiece.cube d n true true) :=
    congrArg (fun c => onePiece (splitAtom h c)) hb
  let s := singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
    (FormalUnion.points (DefectPiece.points d n)) FormalUnion.injective_map
    (X := (onePiece (splitAtom h (b z)) : Objects _))
    (Y := (onePiece (DefectPiece.cube d n true true) : Objects _)) (eqToHom e)
  refine ⟨Fam.memberHom (splitAtomFamily h b) z ≫ s,
    isCoCartesianEdge_memberHom_comp (X := splitAtomFamily h b) z (eqToHom e)
      (v := eqToHom e.symm) (by rw [eqToHom_trans, eqToHom_refl])
      (by rw [eqToHom_trans, eqToHom_refl]), fun z' => ?_, ?_⟩
  · by_cases hzz : z' = z
    · subst hzz
      rw [if_pos rfl]
      refine Fam.Hom.index_of_eq_inr (f := 𝟙 _ ≫ eqToHom e) _ ?_
      exact (congrArg (Fam.compComponent · _) (Fam.memberHom_apply_self _ _)).trans
        (Fam.compComponent_inr_of_eq_inr (𝟙 _) rfl)
    · rw [if_neg hzz]
      exact Fam.Hom.index_of_eq_inl _ ((congrArg (Fam.compComponent · _)
        (Fam.memberHom_apply_of_ne (splitAtomFamily h b) hzz)).trans rfl)
  · have hsM : s ≫ M = singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp)
        _ FormalUnion.injective_map (X := (onePiece (splitAtom h (b z)) : Objects _))
        (Y := (onePiece (tubePiece h) : Objects _)) (eqToHom e ≫ u) :=
      Subtype.ext (funext fun i => by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
        exact Fam.compComponent_inr_of_eq_inr (eqToHom e) hu)
    refine (congrArg₂ Joined (splitAtomsHom_comp_of_keeps h b G hf fun z' hz' =>
      Fam.Hom.eq_inl_of_index_eq_none G (hne z' hz'))
      ((Category.assoc _ _ _).trans (congrArg (Fam.memberHom (splitAtomFamily h b) z ≫ ·)
        hsM))).mpr ?_
    have hj : Joined (onePieceHom (splitAtomHom h (b z)) ≫ (collarUnions h).map f)
        (eqToHom e ≫ u) :=
      joined_splitAtom_to_tube h hb _ _
    exact (hj.map (continuous_singleHom (hC := FormalUnion.continuous_comp
      DefectPiece.continuous_comp) (FormalUnion.points (DefectPiece.points d n))
      FormalUnion.injective_map _ _)).map ((Fam.continuous_comp_hom _ _ _).comp
        (continuous_const.prodMk continuous_id))

/-! ### The merge -/

/-- The family merged into the collar and the split cube. -/
theorem exists_mergeAtoms (hbij : Function.Bijective b) :
    ∃ μ : splitAtomFamily h b ⟶ Fam.singleObj _ _ (collarAndCube h),
      (∀ z, μ.1 z = Sum.inr ⟨(0 : Fin 1), splitAtomIncl h (b z)⟩) ∧
        IsCoCartesianEdge (defectProj d n) (edge μ) := by
  have hdisj : ∀ c c' : Bool, c ≠ c' → Disjoint
      (range ((FormalUnion.points (DefectPiece.points d n)).map (splitAtomIncl h c)))
      (range ((FormalUnion.points (DefectPiece.points d n)).map (splitAtomIncl h c'))) := by
    intro c c' hc
    cases c <;> cases c'
    · exact absurd rfl hc
    · exact (isBinaryDisjointUnion_collarAndCube h).2.1
    · exact (isBinaryDisjointUnion_collarAndCube h).2.1.symm
    · exact absurd rfl hc
  let μ : splitAtomFamily h b ⟶ Fam.singleObj _ _ (collarAndCube h) :=
    ⟨fun z => Sum.inr ⟨(0 : Fin 1), splitAtomIncl h (b z)⟩,
      fun _ _ f _ => FormalUnion.injective_map f, fun i i' j f f' hii' hf hf' => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
        obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf)).2
        obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj hf')).2
        exact hdisj _ _ fun e => hii' (hbij.1 e)⟩
  refine ⟨μ, fun _ => rfl, isCoCartesianEdge_edge_of_joined (fun j inc hinc => ?_)
    (Joined.refl μ)⟩
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  obtain rfl : inc = fun i : {i : Fin m // Fam.Hom.index μ i = some (0 : Fin 1)} =>
      splitAtomIncl h (b i.1) :=
    funext fun i => (eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hinc i))).2).symm
  have hall : ∀ z, Fam.Hom.index μ z = some (0 : Fin 1) := fun z =>
    Fam.Hom.index_of_eq_inr μ (f := splitAtomIncl h (b z)) rfl
  have ht : ∀ (c : Bool) (k : Fin 1),
      FormalUnion.target (splitAtomIncl h c) k = if c then (1 : Fin 2) else 0 := by
    rintro (_ | _) k <;> rfl
  refine FormalUnion.isDisjointUnion_of_bijective DefectPiece.continuous_comp _
    ⟨?_, fun c => ?_⟩
    fun i k => ?_
  · rintro ⟨i, k⟩ ⟨i', k'⟩ e
    change FormalUnion.target _ _ = FormalUnion.target _ _ at e
    rw [ht, ht] at e
    have hii' : i = i' := Subtype.ext (hbij.1 (by
      revert e
      cases b i.1 <;> cases b i'.1 <;> simp))
    subst hii'
    exact congrArg (Sigma.mk i) (Subsingleton.elim (α := Fin 1) k k')
  · obtain ⟨z, hz⟩ := hbij.2 (decide (c = (1 : Fin 2)))
    refine ⟨⟨⟨z, hall z⟩, (0 : Fin 1)⟩, (ht _ _).trans ?_⟩
    rw [hz]
    fin_cases c <;> rfl
  · have hi : ∀ (c : Bool) (k : Fin 1), IsIso ((splitAtomIncl h c).1 k).2 := by
      rintro (_ | _) k <;> exact inferInstanceAs (IsIso (𝟙 _))
    exact hi _ k

/-- **Merging**: a morphism keeping both cubes is the merge followed by a map of the collar and
the split cube into the tube that is a rectilinear one on the collar. -/
theorem exists_splitAtomsHom_merge (hbij : Function.Bijective b)
    (G : halfOnes (d := d) b ⟶ Fam.ofFn _ _ fun _ : Fin 1 => halfOne true)
    (hG : ∀ z, Fam.Hom.index G z = some (0 : Fin 1)) :
    ∃ (μ : splitAtomFamily h b ⟶ Fam.singleObj _ _ (collarAndCube h))
      (u : collarAndCube h ⟶ onePiece (tubePiece h)) (ρ : AtomMap d false true),
      IsCoCartesianEdge (defectProj d n) (edge μ) ∧
      inclCollar h ≫ u = onePieceHom (atomHom h false true ρ) ∧
      splitAtomsHom h b ≫ (defectFamilies h).map G = μ ≫
        singleHom (hC := FormalUnion.continuous_comp DefectPiece.continuous_comp) _
          FormalUnion.injective_map (X := (collarAndCube h : Objects _))
          (Y := (onePiece (tubePiece h) : Objects _)) u := by
  obtain ⟨μ, hμ, hμc⟩ := exists_mergeAtoms h b hbij
  choose f hf using fun z => Fam.Hom.exists_of_index_eq_some G (hG z)
  let g : ∀ z, onePiece (splitAtom h (b z)) ⟶ onePiece (tubePiece h) := fun z =>
    onePieceHom (splitAtomHom h (b z)) ≫ (collarUnions h).map (f z)
  have hcomp : ∀ z, (splitAtomsHom h b ≫ (defectFamilies h).map G).1 z =
      Sum.inr ⟨(0 : Fin 1), g z⟩ := fun z =>
    splitAtomsHom_comp_apply h b G (hf z)
  obtain ⟨z₀, hz₀⟩ := hbij.2 false
  obtain ⟨z₁, hz₁⟩ := hbij.2 true
  have hd : Disjoint (range ((FormalUnion.points (DefectPiece.points d n)).map (g z₀)))
      (range ((FormalUnion.points (DefectPiece.points d n)).map (g z₁))) :=
    (splitAtomsHom h b ≫ (defectFamilies h).map G).2.2 z₀ z₁ _ _ _
      (fun e => Bool.false_ne_true (hz₀.symm.trans ((congrArg b e).trans hz₁)))
      (hcomp z₀) (hcomp z₁)
  have key : ∀ (c : Bool) (z : Fin m), b z = c → ∃ g' : onePiece (splitAtom h c) ⟶
      onePiece (tubePiece h), HEq g' (g z) ∧
      range ((FormalUnion.points (DefectPiece.points d n)).map g') =
        range ((FormalUnion.points (DefectPiece.points d n)).map (g z)) ∧
      (c = false → ∃ ρ : AtomMap d c true, g' = onePieceHom (splitAtomHom h c) ≫
        onePieceHom (atomHom h c true ρ)) := by
    rintro _ z rfl
    obtain ⟨ρ, hρ⟩ := collarUnions_map_halfOne h (f z)
    exact ⟨g z, HEq.rfl, rfl, fun _ => ⟨ρ, congrArg (onePieceHom _ ≫ ·) hρ⟩⟩
  obtain ⟨g₀, hg₀, hr₀, hρ₀⟩ := key false z₀ hz₀
  obtain ⟨g₁, hg₁, hr₁, -⟩ := key true z₁ hz₁
  obtain ⟨ρ, hρ⟩ := hρ₀ rfl
  obtain ⟨u, hu₀, hu₁⟩ := (isBinaryDisjointUnion_collarAndCube h).2.2.2.2 _ g₀ g₁
    (FormalUnion.injective_map _) (FormalUnion.injective_map _)
    ((congrArg₂ Disjoint hr₀ hr₁).mpr hd)
  have hu : ∀ z, splitAtomIncl h (b z) ≫ u = g z := fun z => by
    have aux : ∀ (c : Bool) (z' : Fin m), b z' = c →
        ∀ (g' : onePiece (splitAtom h c) ⟶ onePiece (tubePiece h)), HEq g' (g z') →
          splitAtomIncl h c ≫ u = g' → splitAtomIncl h (b z') ≫ u = g z' := by
      rintro _ z' rfl g' hg' e
      exact e.trans (eq_of_heq hg')
    rcases (Bool.eq_false_or_eq_true (b z)) with e | e
    · obtain rfl : z = z₁ := hbij.1 (e.trans hz₁.symm)
      exact aux true z hz₁ g₁ hg₁ hu₁
    · obtain rfl : z = z₀ := hbij.1 (e.trans hz₀.symm)
      exact aux false z hz₀ g₀ hg₀ hu₀
  refine ⟨μ, u, ρ, hμc, ?_, Subtype.ext (funext fun z => (hcomp z).trans ?_)⟩
  · exact hu₀.trans (hρ.trans ((congrArg (· ≫ _) (onePieceHom_id _)).trans
      (Category.id_comp _)))
  · refine Eq.trans ?_ ((congrArg (Fam.compComponent · _) (hμ z)).trans
      (Fam.compComponent_inr_of_eq_inr _ rfl)).symm
    exact congrArg Sum.inr (congrArg (Sigma.mk _) (hu z).symm)

end FieldTheoryResults.DefectTriple

end
