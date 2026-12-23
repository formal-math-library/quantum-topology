import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.SquareZeroUnderlying
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModuleShifts

/-!
# Pullback squares of trivial square-zero extensions

Let `q : K ⟶ P` be the quotient of a complex by the cells of a complex `L`.  The fibre product of
`K` with itself over `P` is `L ⊕ K`, and the fibre product of `k ⊕ K` with itself over `k ⊕ P` is
`k ⊕ (L ⊕ K)`.  These are pullback squares in the infinity-category of complexes.

## Main results

* `ComplementaryLemmas.CoaffineStack.isPullbackSquare_extension`.
-/

universe u

open CategoryTheory Opposite SimplicialCategory MonoidalCategory CartesianMonoidalCategory Limits
  SSet InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CoherentNerve (ofNerve strictSquare)
open DerivedGeometry DerivedGeometry.SemifreeModule
open DerivedGeometry.DGModule (LevelHom levelHom levelMod)
open FoundationalLemmas.SigmaInfinity FurtherNotions.PerfectModules

attribute [local instance 2000] Preorder.smallCategory

namespace ComplementaryLemmas.CoaffineStack

variable {k : Type u} [CommRing k]

section Levels

variable {R : CommDGAlgCat.{u} k} {L K P E T : SemifreeModule R.obj}
  {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
  {e : P.basis → K.basis}

/-- At every level the direct sum of `L` and `K` is the pullback of `K` along a quotient by the
cells of `L`. -/
theorem existsUnique_levelHom (hq : IsCellQuotient i q h e) {s : E.toDGModule ⟶ L.toDGModule}
    {b : E.toDGModule ⟶ K.toDGModule} {j : L.toDGModule ⟶ E.toDGModule}
    {r : K.toDGModule ⟶ E.toDGModule} (hjs : j ≫ s = 𝟙 _) (hjb : j ≫ b = 0) (hrs : r ≫ s = 0)
    (hrb : r ≫ b = 𝟙 _) (ht : s ≫ j + b ≫ r = 𝟙 _) {d : SimplexCategoryᵒᵖ}
    (x y : LevelHom T K d) (hxy : x ≫ levelHom q d = y ≫ levelHom q d) :
    ∃! z : LevelHom T E d, z ≫ levelHom (s ≫ i + b) d = x ∧ z ≫ levelHom b d = y := by
  have h0 {A B : SemifreeModule R.obj} : levelHom (0 : A.toDGModule ⟶ B.toDGModule) d = 0 :=
    (AddMonoidHom.mk' (fun f : A.toDGModule ⟶ B.toDGModule => levelHom f d)
      (baseChangeHom_add _)).map_zero
  let c : BinaryBicone (levelMod L d).toDGModule (levelMod K d).toDGModule :=
    { pt := (levelMod E d).toDGModule
      fst := levelHom s d
      snd := levelHom b d
      inl := levelHom j d
      inr := levelHom r d
      inl_fst := by rw [← DGModule.levelHom_comp, hjs, DGModule.levelHom_id]
      inl_snd := by rw [← DGModule.levelHom_comp, hjb, h0]
      inr_fst := by rw [← DGModule.levelHom_comp, hrs, h0]
      inr_snd := by rw [← DGModule.levelHom_comp, hrb, DGModule.levelHom_id] }
  have hc : c.fst ≫ c.inl + c.snd ≫ c.inr = 𝟙 c.pt :=
    (congrArg₂ (· + ·) (DGModule.levelHom_comp _ _) (DGModule.levelHom_comp _ _)).symm.trans
      ((baseChangeHom_add _ _ _).symm.trans
        ((congrArg (levelHom · d) ht).trans DGModule.levelHom_id))
  have ha : levelHom (s ≫ i + b) d = c.fst ≫ levelHom i d + c.snd ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (baseChangeHom_add _ _ _).trans (congrArg (· + _) (DGModule.levelHom_comp _ _))
  rw [ha]
  exact existsUnique_of_bicone (𝟙 _) c hc
    (fun f hf => (DGModule.isCellQuotient_levelHom hq d).existsUnique_lift f hf) x y
    (hxy.trans (by rw [Category.id_comp]))

end Levels

section Maps

variable {L M N : SemifreeModule (groundAlgebra k).obj}

/-- Maps to `k ⊕ N` are compared in the ring. -/
theorem hom_ext_toRing {A : DGModule (groundAlgebra k).obj} {f g : A ⟶ (extension N).toDGModule}
    (h : ∀ x, toRing N (f.toLinearMap x) = toRing N (g.toLinearMap x)) : f = g :=
  DGModule.hom_ext fun x => (ofRing_toRing _).symm.trans
    ((congrArg (ofRing N) (h x)).trans (ofRing_toRing _))

/-- The extension of a map, in the ring. -/
theorem toRing_extensionMap (g : M.toDGModule ⟶ N.toDGModule)
    (x : (extension M).toDGModule.carrier) :
    toRing N ((extensionMap g).toLinearMap x) = ringMap g (toRing M x) :=
  toRing_ofRing _

/-- The inclusion of the complex, in the ring. -/
theorem toRing_inclusionMap (x : M.toDGModule.carrier) :
    toRing M ((inclusionMap M).toLinearMap x) =
      (TrivSqZeroExt.inr x : TrivSqZeroExt k (M.basis →₀ k)) := by
  have h : (inclusionMap M).toLinearMap x =
      (Finsupp.mapDomain some (show M.basis →₀ k from x) : Option M.basis →₀ k) :=
    SemifreeModule.mapBasis_apply (M := M) (M' := extension M) some (fun _ => rfl) (fun _ => rfl) x
  rw [h]
  refine TrivSqZeroExt.ext (Finsupp.mapDomain_of_notMem_range _ _ (by simp))
    (Finsupp.ext fun i => ?_)
  exact Finsupp.mapDomain_apply (Option.some_injective _) _ _

/-- The extension of a sum of two maps. -/
theorem extensionMap_add (f g : M.toDGModule ⟶ N.toDGModule) :
    extensionMap (f + g) = projectionMap M ≫ f ≫ inclusionMap N + extensionMap g := by
  refine hom_ext_toRing fun x => ?_
  have h : toRing N ((projectionMap M ≫ f ≫ inclusionMap N + extensionMap g).toLinearMap x) =
      (TrivSqZeroExt.inr (f.toLinearMap (toRing M x).snd) : TrivSqZeroExt k (N.basis →₀ k)) +
        ringMap g (toRing M x) :=
    (map_add (toRing N) _ _).trans (congrArg₂ (· + ·) (toRing_inclusionMap _)
      (toRing_extensionMap g x))
  rw [h, toRing_extensionMap]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_add, fst_ringMap, fst_ringMap]
    exact (zero_add _).symm
  · rw [TrivSqZeroExt.snd_add, snd_ringMap, snd_ringMap]
    rfl

/-- Maps commute with the projections of their extensions. -/
theorem extensionMap_projectionMap (g : M.toDGModule ⟶ N.toDGModule) :
    extensionMap g ≫ projectionMap N = projectionMap M ≫ g :=
  congrArg InducedCategory.Hom.hom ((projection k).naturality (X := M) (Y := N)
    (InducedCategory.homMk g))

/-- Maps commute with the inclusions in their extensions. -/
theorem inclusionMap_extensionMap (g : M.toDGModule ⟶ N.toDGModule) :
    inclusionMap M ≫ extensionMap g = g ≫ inclusionMap N :=
  hom_ext_toRing fun x => (toRing_extensionMap g _).trans
    ((congrArg (ringMap g) (toRing_inclusionMap x)).trans
      ((TrivSqZeroExt.map_inr _ _).trans (toRing_inclusionMap _).symm))

/-- Extensions of composites. -/
theorem extensionMap_comp (f : L.toDGModule ⟶ M.toDGModule) (g : M.toDGModule ⟶ N.toDGModule) :
    extensionMap (f ≫ g) = extensionMap f ≫ extensionMap g :=
  congrArg InducedCategory.Hom.hom ((extensionFunctor k).map_comp (X := L) (Y := M) (Z := N)
    (InducedCategory.homMk f) (InducedCategory.homMk g))

/-- The extension of an identity. -/
theorem extensionMap_id : extensionMap (𝟙 M.toDGModule) = 𝟙 (extension M).toDGModule :=
  congrArg InducedCategory.Hom.hom ((extensionFunctor k).map_id M)

/-- The inclusion of a generator. -/
theorem inclusionMap_gen (i : M.basis) : (inclusionMap M).toLinearMap (M.gen i).val =
    ((extension M).gen (some i)).val :=
  SemifreeModule.mapBasis_gen (M' := extension M) some (fun _ => rfl) (fun _ => rfl) i

/-- The generator of `k` is the unit of the ring. -/
theorem toRing_gen_none : toRing M ((extension M).gen none).val = 1 :=
  TrivSqZeroExt.ext Finsupp.single_eq_same (Finsupp.some_single_none _)

/-- The extension of a quotient by cells is a quotient by the same cells. -/
theorem isCellQuotient_extensionMap {K P : SemifreeModule (groundAlgebra k).obj}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
    {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) :
    IsCellQuotient (K := extension K) (P := extension P) (i ≫ inclusionMap K) (extensionMap q)
      (fun l => some (h l)) (Option.map e) where
  injective := (Option.some_injective _).comp hq.injective
  injective_section := Option.map_injective hq.injective_section
  range_section := by
    ext o
    rcases o with _ | b
    · exact ⟨fun _ ⟨l, hl⟩ => Option.some_ne_none _ hl, fun _ => ⟨none, rfl⟩⟩
    · refine ⟨fun ⟨p, hp⟩ ⟨l, hl⟩ => ?_, fun hb => ?_⟩
      · obtain ⟨p', -, hp'⟩ := Option.map_eq_some_iff.1 hp
        exact hq.section_ne p' l ((Option.some_injective _ hl).trans hp'.symm)
      · obtain ⟨l, rfl⟩ | ⟨p, rfl⟩ := hq.eq_incl_or_eq_section b
        · exact absurd ⟨l, rfl⟩ hb
        · exact ⟨some p, rfl⟩
  degree := hq.degree
  degree_section p := by
    rcases p with _ | p
    · rfl
    · exact hq.degree_section p
  map_gen l := (congrArg (inclusionMap K).toLinearMap (hq.map_gen l)).trans (inclusionMap_gen _)
  proj_incl l := by
    rw [← inclusionMap_gen]
    refine (congrArg (fun f => f.toLinearMap (K.gen (h l)).val)
      (inclusionMap_extensionMap q)).trans ?_
    exact (congrArg (inclusionMap P).toLinearMap (hq.proj_incl l)).trans (map_zero _)
  proj_gen p := by
    rcases p with _ | p
    · exact (congrArg (fun t => ofRing P (ringMap q t)) toRing_gen_none).trans
        ((congrArg (ofRing P) ((map_one _).trans toRing_gen_none.symm)).trans (ofRing_toRing _))
    · refine (congrArg (extensionMap q).toLinearMap (inclusionMap_gen (e p))).symm.trans ?_
      refine (congrArg (fun f => f.toLinearMap (K.gen (e p)).val)
        (inclusionMap_extensionMap q)).trans ?_
      exact (congrArg (inclusionMap P).toLinearMap (hq.proj_gen p)).trans (inclusionMap_gen p)

/-- At every level the extension of the direct sum of `L` and `K` is the pullback of the extension
of `K` along that of a quotient by the cells of `L`. -/
theorem existsUnique_levelHom_extension {E K P T : SemifreeModule (groundAlgebra k).obj}
    {i : L.toDGModule ⟶ K.toDGModule} {q : K.toDGModule ⟶ P.toDGModule} {h : L.basis → K.basis}
    {e : P.basis → K.basis} (hq : IsCellQuotient i q h e) {s : E.toDGModule ⟶ L.toDGModule}
    {b : E.toDGModule ⟶ K.toDGModule} {j : L.toDGModule ⟶ E.toDGModule}
    {r : K.toDGModule ⟶ E.toDGModule} (hjs : j ≫ s = 𝟙 _) (hjb : j ≫ b = 0) (hrs : r ≫ s = 0)
    (hrb : r ≫ b = 𝟙 _) (ht : s ≫ j + b ≫ r = 𝟙 _) {d : SimplexCategoryᵒᵖ}
    (x y : LevelHom T (extension K) d)
    (hxy : x ≫ levelHom (extensionMap q) d = y ≫ levelHom (extensionMap q) d) :
    ∃! z : LevelHom T (extension E) d,
      z ≫ levelHom (extensionMap (s ≫ i + b)) d = x ∧ z ≫ levelHom (extensionMap b) d = y := by
  have ha : extensionMap (s ≫ i + b) =
      (projectionMap E ≫ s) ≫ i ≫ inclusionMap K + extensionMap b := by
    rw [extensionMap_add]
    simp only [Category.assoc]
  rw [ha]
  refine existsUnique_levelHom (isCellQuotient_extensionMap hq) (j := j ≫ inclusionMap E)
    (r := extensionMap r) ?_ ?_ ?_ ?_ ?_ x y hxy
  · rw [Category.assoc, ← Category.assoc (inclusionMap E), inclusionMap_projectionMap,
      Category.id_comp, hjs]
  · rw [Category.assoc, inclusionMap_extensionMap, ← Category.assoc, hjb, zero_comp]
  · rw [← Category.assoc, extensionMap_projectionMap, Category.assoc, hrs, comp_zero]
  · rw [← extensionMap_comp, hrb, extensionMap_id]
  · rw [← extensionMap_comp, ← extensionMap_id, ← ht, extensionMap_add]
    simp only [Category.assoc]

end Maps

section Squares

variable {L K P : SemifreeModule (groundAlgebra k).obj} {i : L.toDGModule ⟶ K.toDGModule}
  {q : K.toDGModule ⟶ P.toDGModule}

/-- The fibre product of `K` with itself along `q`, where `i` is the kernel of `q`. -/
noncomputable def fibreSquare (w : i ≫ q = 0) :
    Fin 2 × Fin 2 ⥤ SemifreeModuleCat (groundAlgebra k).obj :=
  squareOfMaps (C := SemifreeModuleCat (groundAlgebra k).obj) (A := sigma (cylinderEnds L K))
    (B := K) (A' := K) (B' := P)
    (InducedCategory.homMk ((sumBicone L K).fst ≫ i + (sumBicone L K).snd))
    (InducedCategory.homMk (sumBicone L K).snd) (InducedCategory.homMk q)
    (InducedCategory.homMk q) (InducedCategory.hom_ext (by
      change (sumBicone L K).snd ≫ q = ((sumBicone L K).fst ≫ i + (sumBicone L K).snd) ≫ q
      rw [Preadditive.add_comp, Category.assoc, w, comp_zero, zero_add]))

/-- **The extensions of a fibre product form a pullback square.** -/
theorem isPullbackSquare_extension [Algebra ℚ k] {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : IsCellQuotient i q h e) :
    IsPullbackSquare
      ((unitSquareTriangle 0 1).map (strictSquare (fibreSquare hq.incl_comp_proj ⋙
        extensionFunctor k ⋙ moduleFunctor (groundSemifree k))))
      ((unitSquareTriangle 1 0).map (strictSquare (fibreSquare hq.incl_comp_proj ⋙
        extensionFunctor k ⋙ moduleFunctor (groundSemifree k)))) := by
  have hF := fibration_eHomWhiskerLeft_cellQuotient (R := groundSemifree k)
    (L := L) (K := extension K) (P := extension P) (isCellQuotient_extensionMap hq)
  have hmap : ∀ {M N : SemifreeModuleCat (groundAlgebra k).obj} {f g : M ⟶ N}, f = g →
      (extensionFunctor k ⋙ moduleFunctor (groundSemifree k)).map f =
        (extensionFunctor k ⋙ moduleFunctor (groundSemifree k)).map g := fun h => h ▸ rfl
  let c := sumBicone L K
  refine isPullbackSquare_of_levelHom _ (a := extensionMap (c.fst ≫ i + c.snd))
    (b := extensionMap c.snd) (p := extensionMap q) (q := extensionMap q)
    (hmap (squareOfMaps_top _ _ _ _ _ _)) (hmap (squareOfMaps_left _ _ _ _ _ _))
    (hmap (squareOfMaps_right _ _ _ _ _ _)) (hmap (squareOfMaps_bottom _ _ _ _ _ _)) hF hF
    fun T d x y hxy => ?_
  exact existsUnique_levelHom_extension (E := sigma (cylinderEnds L K)) hq c.inl_fst c.inl_snd
    c.inr_fst c.inr_snd (sumBicone_total L K) x y hxy

end Squares

end ComplementaryLemmas.CoaffineStack
