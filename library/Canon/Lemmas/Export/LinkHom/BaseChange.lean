import Canon.ClarkMorrisonWalker.Homogeneous
import Canon.ClarkMorrisonWalker.StepEntry
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Change of coefficients of disoriented cobordisms

A ring map `f : R →+* S` that takes the parameter `ω` to `ω'` takes combinations of disoriented
cobordisms over `R` to combinations over `S`, relations to relations, and so chain maps between
disoriented complexes over `R` to chain maps over `S`, keeping degrees and homotopies.

## Main definitions and results

* `Export.disCobBaseChange`: the functor, with `Export.disCobBaseChange_ofSurface` and
  `Export.disCobBaseChange_smul`;
* `Export.exists_ringHom_gaussianI`: `i` maps to every square root of minus one;
* `Export.baseChangeChainMap`, with `Export.chainEntry_baseChangeChainMap`,
  `Export.baseChangeHomotopy` and `Export.isHomogeneous_baseChangeChainMap`.
-/

noncomputable section

open CategoryTheory ClarkMorrisonWalker

namespace Export

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

/-- A combination of cobordisms with its coefficients changed. -/
def freeBaseMap {U V : DisorientedSmoothing} (x : Free.of R U ⟶ Free.of R V) :
    Free.of S U ⟶ Free.of S V :=
  Finsupp.mapRange f f.map_zero x

theorem freeBaseMap_single {U V : DisorientedSmoothing} (c : U ⟶ V) (r : R) :
    freeBaseMap f (Finsupp.single c r : Free.of R U ⟶ Free.of R V) = Finsupp.single c (f r) :=
  Finsupp.mapRange_single

theorem freeBaseMap_zero {U V : DisorientedSmoothing} :
    freeBaseMap f (0 : Free.of R U ⟶ Free.of R V) = 0 :=
  Finsupp.mapRange_zero

theorem freeBaseMap_add {U V : DisorientedSmoothing} (x y : Free.of R U ⟶ Free.of R V) :
    freeBaseMap f (x + y) = freeBaseMap f x + freeBaseMap f y :=
  Finsupp.mapRange_add (hf := f.map_zero) f.map_add x y

/-- Changing coefficients respects composition. -/
theorem freeBaseMap_comp {U V W : DisorientedSmoothing} (x : Free.of R U ⟶ Free.of R V)
    (y : Free.of R V ⟶ Free.of R W) :
    freeBaseMap f (x ≫ y) = freeBaseMap f x ≫ freeBaseMap f y := by
  show Finsupp.mapRange.addMonoidHom f.toAddMonoidHom
      (Finsupp.sum (x : (U ⟶ V) →₀ R) fun a s => Finsupp.sum (y : (V ⟶ W) →₀ R)
        fun b t => Finsupp.single (a ≫ b) (s * t)) =
    Finsupp.sum (Finsupp.mapRange f f.map_zero (x : (U ⟶ V) →₀ R)) fun a s =>
      Finsupp.sum (Finsupp.mapRange f f.map_zero (y : (V ⟶ W) →₀ R))
        fun b t => Finsupp.single (a ≫ b) (s * t)
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  simp

/-- The change of coefficients of formal combinations of disoriented cobordisms. -/
def freeBaseChange : Free R DisorientedSmoothing ⥤ Free S DisorientedSmoothing where
  obj X := Free.of S (X : DisorientedSmoothing)
  map x := freeBaseMap f x
  map_id X := by
    refine Finsupp.mapRange_single.trans ?_
    rw [f.map_one]
    rfl
  map_comp x y := freeBaseMap_comp f x y

instance : (freeBaseChange f).Additive where
  map_add {_ _ a b} := Finsupp.mapRange_add (hf := f.map_zero) f.map_add a b

theorem freeBaseChange_glueRelation (T : DisorientedSmoothing) {M : DisorientedSmoothing}
    (p : DisorientedSurface M DisorientedSmoothing.empty →₀ R) :
    (freeBaseChange f).map (glueRelation T ⟨M, p⟩) =
      glueRelation T ⟨M, p.mapRange f f.map_zero⟩ :=
  (Finsupp.mapDomain_mapRange _ p f f.map_zero f.map_add).symm

variable {f} {ω : Rˣ} {ω' : Sˣ}

/-- The change of coefficients takes the local relations to local relations. -/
theorem mapRange_mem_localRelations (hω : f ω = ω') {r : LocalCombination R}
    (hr : r ∈ localRelations R ω) :
    (⟨r.1, r.2.mapRange f f.map_zero⟩ : LocalCombination S) ∈ localRelations S ω' := by
  have hinv : f ((ω⁻¹ : Rˣ) : R) = ((ω'⁻¹ : Sˣ) : S) := by
    have hu : Units.map f.toMonoidHom ω = ω' := Units.ext hω
    rw [← hu, ← map_inv]
    rfl
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.mapRange_single, Finsupp.mapRange_sub, hω, hinv]

/-- The change of coefficients takes what vanishes modulo the relations to what does. -/
theorem freeBaseChange_mem_relationSpan (hω : f ω = ω') {X Y : Free R DisorientedSmoothing}
    {z : X ⟶ Y} (hz : z ∈ relationSpan (localRelations R ω) X Y) :
    (freeBaseChange f).map z ∈ relationSpan (localRelations S ω')
      ((freeBaseChange f).obj X) ((freeBaseChange f).obj Y) := by
  induction hz using Submodule.span_induction with
  | zero =>
    rw [Functor.map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [Functor.map_add]
    exact add_mem ha hb
  | mem z hz =>
    obtain ⟨⟨M, p⟩, hr, T, a, b, rfl⟩ := hz
    refine Submodule.subset_span ⟨⟨M, p.mapRange f f.map_zero⟩,
      mapRange_mem_localRelations hω hr, T, (freeBaseChange f).map a, (freeBaseChange f).map b, ?_⟩
    rw [Functor.map_comp, Functor.map_comp, freeBaseChange_glueRelation]
    rfl
  | smul c a _ ha =>
    have h : (freeBaseChange f).map (c • a) = f c • (freeBaseChange f).map a :=
      Finsupp.mapRange_smul' (hf := f.map_zero) c (f c) a (fun x => f.map_mul c x)
    rw [h]
    exact Submodule.smul_mem _ _ ha

/-- The change of coefficients of disoriented cobordisms modulo the relations. -/
def disCobBaseChange (hω : f ω = ω') : DisCob R ω ⥤ DisCob S ω' :=
  CategoryTheory.Quotient.lift _ (freeBaseChange f ⋙ DisCob.classFunctor S ω')
    fun _ _ x y h => CategoryTheory.Quotient.sound _ (by
      show _ - _ ∈ _
      rw [← Functor.map_sub]
      exact freeBaseChange_mem_relationSpan hω h)

instance disCobBaseChange_additive (hω : f ω = ω') : (disCobBaseChange hω).Additive where
  map_add {X Y a b} := by
    have : (DisCob.classFunctor R ω).Full :=
      inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
    obtain ⟨a, rfl⟩ := (DisCob.classFunctor R ω).map_surjective a
    obtain ⟨b, rfl⟩ := (DisCob.classFunctor R ω).map_surjective b
    exact (congrArg (disCobBaseChange hω).map (DisCob.classFunctor R ω).map_add.symm).trans
      (freeBaseChange f ⋙ DisCob.classFunctor S ω').map_add

/-- The change of coefficients keeps the class of a cobordism. -/
theorem disCobBaseChange_ofCobordism (hω : f ω = ω') {U V : DisorientedSmoothing}
    (c : DisorientedCobordism U V) :
    (disCobBaseChange hω).map (DisCob.ofCobordism c : (DisCob.of U : DisCob R ω) ⟶ DisCob.of V) =
      (DisCob.ofCobordism c : (DisCob.of U : DisCob S ω') ⟶ DisCob.of V) := by
  refine congrArg (DisCob.classFunctor S ω').map ?_
  exact (freeBaseMap_single f c 1).trans (congrArg (Finsupp.single c) f.map_one)

/-- The change of coefficients keeps the class of a surface. -/
theorem disCobBaseChange_ofSurface (hω : f ω = ω') {U V : DisorientedSmoothing}
    (Y : DisorientedSurface U V) :
    (disCobBaseChange hω).map (DisCob.ofSurface Y : (DisCob.of U : DisCob R ω) ⟶ DisCob.of V) =
      (DisCob.ofSurface Y : (DisCob.of U : DisCob S ω') ⟶ DisCob.of V) :=
  disCobBaseChange_ofCobordism hω _

/-- The change of coefficients is semilinear. -/
theorem disCobBaseChange_smul (hω : f ω = ω') {X Y : DisCob R ω} (c : R) (x : X ⟶ Y) :
    (disCobBaseChange hω).map (c • x) = f c • (disCobBaseChange hω).map x := by
  have : (DisCob.classFunctor R ω).Full :=
    inferInstanceAs (CategoryTheory.Quotient.functor (relationRel ω)).Full
  obtain ⟨x, rfl⟩ := (DisCob.classFunctor R ω).map_surjective x
  refine congrArg (DisCob.classFunctor S ω').map ?_
  exact Finsupp.mapRange_smul' (hf := f.map_zero) c (f c) x (fun y => f.map_mul c y)

/-- The change of coefficients keeps the edge maps of a cube. -/
theorem disCobBaseChange_edgeMap (hω : f ω = ω') (P : Diagram.PD) (o : P.Orientation)
    (s t : P.State) :
    (disCobBaseChange hω).map (P.edgeMap o R ω s t) = P.edgeMap o S ω' s t := by
  rw [Diagram.PD.edgeMap, Functor.map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rw [disCobBaseChange_smul, disCobBaseChange_ofSurface, map_pow, map_neg, map_one]
    rfl
  · exact Functor.map_zero _ _ _

section Complexes

variable {X Y : BarNatan.OrientedTangleDiagram []}

/-- The chain map with the entries of a chain map, read over the other coefficients. -/
def baseChangeChainMap (hω : f ω = ω') (φ : recordComplex R ω X ⟶ recordComplex R ω Y) :
    recordComplex S ω' X ⟶ recordComplex S ω' Y :=
  CochainComplex.ofHom (fun r p q => (disCobBaseChange hω).map (φ.f r p q)) fun r => by
    have h0 := φ.comm r (r + 1)
    dsimp only [recordComplex, Diagram.PD.disorientedComplex] at h0 ⊢
    simp only [CochainComplex.of_d] at h0 ⊢
    funext p u
    let F := disCobBaseChange hω
    have h := congrArg F.map
      (((Mat_.comp_apply (φ.f r) (Y.toCode.1.cubeDifferential Y.toCode.2 R ω r) p u).symm.trans
        (congrFun (congrFun h0 p) u)).trans
        (Mat_.comp_apply (X.toCode.1.cubeDifferential X.toCode.2 R ω r) (φ.f (r + 1)) p u))
    refine (Mat_.comp_apply _ _ p u).trans (Eq.trans ?_ (Mat_.comp_apply _ _ p u).symm)
    refine (Finset.sum_congr rfl fun q _ => ?_).trans
      (((F.map_sum _ _).symm.trans (h.trans (F.map_sum _ _))).trans
        (Finset.sum_congr rfl fun q _ => ?_))
    · exact (congrArg (_ ≫ ·) (disCobBaseChange_edgeMap hω _ _ _ _).symm).trans
        (F.map_comp _ _).symm
    · exact (F.map_comp _ _).trans (congrArg (· ≫ _) (disCobBaseChange_edgeMap hω _ _ _ _))

/-- The entries of the changed chain map. -/
theorem chainEntry_baseChangeChainMap (hω : f ω = ω')
    (φ : recordComplex R ω X ⟶ recordComplex R ω Y) (a a') :
    chainEntry (baseChangeChainMap hω φ) a a' =
      (disCobBaseChange hω).map (chainEntry φ a a') := by
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a
  · have h : chainEntry φ a a' = φ.f _ ⟨a, rfl⟩ ⟨a', hr⟩ := dif_pos hr
    exact (dif_pos hr).trans (congrArg (disCobBaseChange hω).map h).symm
  · have h : chainEntry φ a a' = 0 := dif_neg hr
    exact (dif_neg hr).trans (((disCobBaseChange hω).map_zero _ _).symm.trans
      (congrArg (disCobBaseChange hω).map h).symm)

/-- The differential read over the other coefficients. -/
theorem map_recordComplex_d (hω : f ω = ω') (Z : BarNatan.OrientedTangleDiagram []) (i j : ℤ)
    (p : ((recordComplex R ω Z).X i).ι) (q : ((recordComplex R ω Z).X j).ι) :
    (disCobBaseChange hω).map ((recordComplex R ω Z).d i j p q) =
      (recordComplex S ω' Z).d i j p q := by
  by_cases h : i + 1 = j
  · subst h
    dsimp only [recordComplex, Diagram.PD.disorientedComplex]
    rw [CochainComplex.of_d, CochainComplex.of_d]
    exact disCobBaseChange_edgeMap hω _ _ _ _
  · rw [HomologicalComplex.shape _ i j h, HomologicalComplex.shape _ i j h]
    exact (disCobBaseChange hω).map_zero _ _

/-- The change of coefficients keeps degrees. -/
theorem disCobBaseChange_mem_ofDegree (hω : f ω = ω') {U V : DisorientedSmoothing} {n : ℤ}
    {x : (DisCob.of U : DisCob R ω) ⟶ DisCob.of V} (hx : x ∈ DisCob.ofDegree R ω n U V) :
    (disCobBaseChange hω).map x ∈ DisCob.ofDegree S ω' n U V := by
  induction hx using Submodule.span_induction with
  | zero =>
    rw [Functor.map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [Functor.map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [disCobBaseChange_smul]
    exact Submodule.smul_mem _ _ ha
  | mem z hz =>
    obtain ⟨c, hc, rfl⟩ := hz
    exact Submodule.subset_span ⟨c, hc, disCobBaseChange_ofCobordism hω c⟩

/-- The changed chain map of a homogeneous chain map is homogeneous of the same degree. -/
theorem isHomogeneous_baseChangeChainMap (hω : f ω = ω')
    {φ : recordComplex R ω X ⟶ recordComplex R ω Y} {n : ℤ}
    (hφ : IsHomogeneous φ (X.toCode.1.disorientedComplex X.toCode.2 R ω).2
      (Y.toCode.1.disorientedComplex Y.toCode.2 R ω).2 n) :
    IsHomogeneous (baseChangeChainMap hω φ) (X.toCode.1.disorientedComplex X.toCode.2 S ω').2
      (Y.toCode.1.disorientedComplex Y.toCode.2 S ω').2 n :=
  fun r p q => disCobBaseChange_mem_ofDegree hω (hφ r p q)

/-- A homotopy with its coefficients changed. -/
def baseChangeHomotopy (hω : f ω = ω') {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (H : Homotopy φ ψ) : Homotopy (baseChangeChainMap hω φ) (baseChangeChainMap hω ψ) where
  hom i j := fun p q => (disCobBaseChange hω).map (H.hom i j p q)
  zero i j h := funext fun p => funext fun q =>
    (congrArg (disCobBaseChange hω).map (congrFun (congrFun (H.zero i j h) p) q)).trans
      ((disCobBaseChange hω).map_zero _ _)
  comm i := by
    let F := disCobBaseChange hω
    have hi : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have hi' : (ComplexShape.up ℤ).Rel (i - 1) i := sub_add_cancel i 1
    have h0 := H.comm i
    rw [dNext_eq _ hi, prevD_eq _ hi'] at h0
    refine Eq.trans ?_ (congrArg (· + _)
      (congrArg₂ (· + ·) (dNext_eq _ hi) (prevD_eq _ hi'))).symm
    funext p q
    have h := congrArg F.map (congrFun (congrFun h0 p) q)
    refine h.trans ?_
    refine (F.map_add).trans (congrArg₂ (· + ·) ((F.map_add).trans (congrArg₂ (· + ·) ?_ ?_)) rfl)
    · refine (congrArg F.map (Mat_.comp_apply ((recordComplex R ω X).d i (i + 1))
        (H.hom (i + 1) i) p q)).trans
        ((F.map_sum _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ p q).symm))
      refine Finset.sum_congr rfl fun u _ => (F.map_comp _ _).trans (congrArg (· ≫ _) ?_)
      exact map_recordComplex_d hω X i (i + 1) p u
    · refine (congrArg F.map (Mat_.comp_apply (H.hom i (i - 1))
        ((recordComplex R ω Y).d (i - 1) i) p q)).trans
        ((F.map_sum _ _).trans (Eq.trans ?_ (Mat_.comp_apply _ _ p q).symm))
      refine Finset.sum_congr rfl fun u _ => (F.map_comp _ _).trans (congrArg (_ ≫ ·) ?_)
      exact map_recordComplex_d hω Y (i - 1) i u q

end Complexes

/-- A square root of minus one is the image of the unit `i` of the Gaussian integers. -/
theorem exists_ringHom_gaussianI (ω : Rˣ) (hω : (ω : R) ^ 2 = -1) :
    ∃ g : GaussianInt →+* R, g (gaussianI : GaussianInt) = ω :=
  ⟨Zsqrtd.lift ⟨(ω : R), by rw [← pow_two, hω]; norm_num⟩, by simp [Zsqrtd.lift, gaussianI]⟩

end Export

end
