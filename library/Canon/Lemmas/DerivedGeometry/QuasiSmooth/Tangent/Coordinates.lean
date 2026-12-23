import Canon.DerivedGeometry.QuasiSmooth.DerivedFibre
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Fibre.Presentation
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.CellClasses

/-!
# The classes of the coordinates of a derived fibre

On the fibre over `0` of `φ : Spec R → 𝔸^m` with `R` smooth the coordinates give classes of degree
two.  They generate all of them, and their relations are the vectors of derivatives of the `φ l`
by the derivations of `R`.

* `DerivedGeometry.CellExtension.exists_coordinateClasses`: for cells bounding coordinates;
* `DerivedGeometry.DerivedFibrePresentation.exists_coordinateClasses`: for a presentation.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry

open DGModule FreeGenerators DG Amplitude

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k]

variable [Algebra ℚ k] {A U : CommDGAlgCat.{u} k} (GA : FreeGenerators A) (GU : FreeGenerators U)

omit [Algebra ℚ k] in
/-- An identity on the generators of degree one extends to the chains of degree one. -/
theorem evalValues_eq_of_gen {φ ψ : GA.Index → A.zeroHomology}
    (h : ∀ i, GA.degree i = 1 →
      φ i = evalValues GA (𝟙 A) ψ (GA.linearPart (A.obj.d (GA.gen i))))
    {y : GA.LinearModule} (hy : y ∈ GA.linearPiece 1) :
    evalValues GA (𝟙 A) φ y = evalValues GA (𝟙 A) ψ (GA.linearD y) := by
  rw [← y.sum_single, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : GA.degree i = 1 := by_contra fun hne =>
    Finsupp.mem_support_iff.1 hi ((GA.mem_linearPiece).1 hy i hne)
  show evalValues GA (𝟙 A) φ (Finsupp.single i (y i)) =
    evalValues GA (𝟙 A) ψ (GA.linearD (Finsupp.single i (y i)))
  rw [GA.linearD_single, LinearMap.map_smulₛₗ, evalValues_single, ← h i hi, smul_eq_mul]
  rfl

/-- The classes of the values of a pulled back map. -/
theorem classValue_pullback (f : U ⟶ A)
    (g : homCycles (differentials A) (DGModule.self A.obj) (-1)) (i : GU.Index) :
    classValue GU GA
        ((show ((differentials A).restrictScalars f.hom).carrier →+ (valueModule f).carrier from
          g.1).comp (differentialsMap f)) i =
      evalValues GA (𝟙 A) (classValue GA GA g.1) (GA.linearPart (f.hom.toAlgHom (GU.gen i))) := by
  show GA.classZero (show A.obj.carrier from
    g.1 (differentialsMap f (universalDerivation U (GU.gen i)))) = _
  rw [differentialsMap_universalDerivation]
  exact classZero_apply_universalDerivation GA GA (𝟙 A) (toValueModule g).2.1 _

omit [Algebra ℚ k] in
/-- A combination of classes is the class of a cycle with the combined values. -/
theorem exists_classValue_sum {ι : Type u} [Fintype ι] (a : ι → A.zeroHomology)
    (g : ι → homCycles (differentials A) (DGModule.self A.obj) (-1)) :
    ∃ g' : homCycles (differentials A) (DGModule.self A.obj) (-1),
      homClass g' = ∑ j, a j • homClass (g j) ∧
        ∀ i, classValue GA GA g'.1 i = ∑ j, a j * classValue GA GA (g j).1 i := by
  choose b hb using fun j => toZeroHomology_surjective (a j)
  let g₀ : ι → homCycles (differentials A) (DGModule.self A.obj) (-1) := fun j =>
    ⟨(scalarCycle (DGModule.self A.obj) (b j)).1.comp (g j).1,
      comp_mem_homCycles (add_zero _) (scalarCycle (DGModule.self A.obj) (b j)).2 (g j).2⟩
  refine ⟨∑ j, g₀ j, (map_sum (QuotientAddGroup.mk'
      ((homBoundaries (differentials A) (DGModule.self A.obj) (-1)).addSubgroupOf
        (homCycles (differentials A) (DGModule.self A.obj) (-1)))) g₀ Finset.univ).trans
    (Finset.sum_congr rfl fun j _ => ?_), fun i => ?_⟩
  · show homClass (g₀ j) = _
    rw [← hb j, smul_homHomology, homComp_homClass]
  · show GA.classZero (show A.obj.carrier from
      (∑ j, g₀ j).1 (universalDerivation A (GA.gen i))) = _
    rw [AddSubmonoidClass.coe_finsetSum, AddMonoidHom.finsetSum_apply]
    refine (map_sum GA.classZero _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (map_mul GA.classZero (b j).1 _).trans ?_
    rw [classZero_cycle, hb]
    rfl

namespace CellExtension

variable [Module.Projective U.zeroHomology Ω[U.zeroHomology⁄k]]
  (E : CellExtension U) [Fintype E.Index] (hdeg : ∀ j, E.degree j = 1)
  {z : E.Index → U.zeroCycles}
  (hz : ∀ j, E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom (z j).1)
  (h : E.total ⟶ A) (hgen : ∀ j, h.hom.toAlgHom (E.gen j) = 0)
  (hinj : ∀ (m : ℤ), ∀ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
    h.hom.toAlgHom b = A.obj.d a → ∃ c ∈ E.total.obj.deg (m + 1), E.total.obj.d c = b)
  (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
    ∃ b ∈ E.total.obj.deg m, E.total.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
      a = h.hom.toAlgHom b + A.obj.d c)
  (hexA : IsExactAfterTensor GA)
  (hcA : ∀ d, ∃ e : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ y, GA.linearDiff (d + 1) (e (GA.linearDiff (d + 1) y)) = GA.linearDiff (d + 1) y)
  (hexU : IsExactAfterTensor GU)
  (hcU : ∀ d, ∃ e : GU.linearPiece (d + 1) →ₗ[U.zeroHomology] GU.linearPiece (d + 2),
    ∀ y, GU.linearDiff (d + 1) (e (GU.linearDiff (d + 1) y)) = GU.linearDiff (d + 1) y)
  (h₁ : ∀ w : GU.LinearModule, (∀ i, GU.degree i ≠ 1 → w i = 0) → GU.linearD w = 0 →
    ∃ v : GU.LinearModule, (∀ i, GU.degree i ≠ 2 → v i = 0) ∧ GU.linearD v = w)
  (hsurj₀ : Function.Surjective (mapZeroHomology (E.incl ≫ h)))
  (σ : E.Index → GU.Index) (hσ : Function.Injective σ)
  (hσz : ∀ j, GU.gen (σ j) = (z j).1 ∧ GU.degree (σ j) = 0)

open scoped Classical in
include GA hdeg hz hgen hinj hsurj hexA hcA hexU hcU h₁ hsurj₀ hσ hσz in
/-- **Coordinate classes.** Each coordinate has a class, whose pullback to the base is the
differential of a map with the values `δ_jl` on the differentials of the coordinates; these
classes generate, and their relations are the values of derivations. -/
theorem exists_coordinateClasses [Fact (IsSemifree A)] :
    ∃ c : E.Index → DegreeTwoClass A,
      (∀ j, ∃ g : homCycles (differentials A) (DGModule.self A.obj) (-1), homClass g = c j ∧
        ∃ s ∈ gradedHom (differentials U) (valueModule (E.incl ≫ h)) 0,
          (∀ x, homD (differentials U) (valueModule (E.incl ≫ h)) 0 s x =
            g.1 (differentialsMap (E.incl ≫ h) x)) ∧
          ∀ l, s (universalDerivation U (z l).1) =
            ((if l = j then 1 else 0 : A.obj.carrier) :)) ∧
      Function.Surjective (Fintype.linearCombination A.zeroHomology c) ∧
      ∀ a : E.Index → A.zeroHomology, Fintype.linearCombination A.zeroHomology c a = 0 ↔
        ∃ D : Derivation k U.zeroHomology U.zeroHomology, ∀ l,
          a l = mapZeroHomology (E.incl ≫ h) (D (U.toZeroHomology (z l))) := by
  have hfam := fun ξ : E.Index → A.zeroHomology =>
    E.exists_family_of_coordinates GA GU hdeg hz h hgen hinj hsurj ξ
  choose χ hχ₁ hχ₂ ψ hψ hψz using fun j : E.Index => hfam fun l => if l = j then 1 else 0
  -- the cycles
  choose g hg using fun j => exists_homCycles_classValue GA GA (𝟙 A) hexA hcA (χ j) (hχ₁ j)
    fun i _ => by
      have e := hχ₂ j (Finsupp.single i 1)
      rwa [GA.linearD_single, one_smul] at e
  let g' : E.Index → homCycles (differentials A) (DGModule.self A.obj) (-1) := fun j =>
    ⟨(g j).1, (g j).2⟩
  have hgv : ∀ j, classValue GA GA (g' j).1 = χ j := hg
  -- combinations
  have hcomb : ∀ a : E.Index → A.zeroHomology,
      ∃ ga : homCycles (differentials A) (DGModule.self A.obj) (-1),
        homClass ga = Fintype.linearCombination A.zeroHomology (fun j => homClass (g' j)) a ∧
        ∃ ψa : GU.Index → A.zeroHomology,
          (∀ x ∈ GU.linearPiece 1, evalValues GA (𝟙 A) (classValue GA GA ga.1)
              (linearComplexMap GA GU (E.incl ≫ h) x) =
            -evalValues GU (E.incl ≫ h) ψa (GU.linearD x)) ∧
          ∀ l, evalValues GU (E.incl ≫ h) ψa (GU.linearPart (z l).1) = a l := fun a => by
    obtain ⟨ga, hga, hgav⟩ := exists_classValue_sum GA a g'
    have hlin : ∀ (φ : E.Index → GU.Index → A.zeroHomology) (x : GU.LinearModule),
        evalValues GU (E.incl ≫ h) (fun i => ∑ j, a j * φ j i) x =
          ∑ j, a j * evalValues GU (E.incl ≫ h) (φ j) x := fun φ x => by
      induction x using Finsupp.induction_linear with
      | zero => simp only [LinearMap.map_zero, mul_zero, Finset.sum_const_zero]
      | add p q hp hq => simp only [LinearMap.map_add, hp, hq, mul_add, Finset.sum_add_distrib]
      | single i c => simp only [evalValues_single, Finset.mul_sum, mul_left_comm]
    have hlinA : ∀ y : GA.LinearModule, evalValues GA (𝟙 A) (classValue GA GA ga.1) y =
        ∑ j, a j * evalValues GA (𝟙 A) (χ j) y := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp only [LinearMap.map_zero, mul_zero, Finset.sum_const_zero]
      | add p q hp hq => simp only [LinearMap.map_add, hp, hq, mul_add, Finset.sum_add_distrib]
      | single i c => simp only [evalValues_single, hgav, hgv, Finset.mul_sum, mul_left_comm]
    refine ⟨ga, by rw [hga, Fintype.linearCombination_apply], fun i => ∑ j, a j * ψ j i,
      fun x hx => ?_, fun l => ?_⟩
    · rw [hlinA, hlin, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hψ j x hx, mul_neg]
    · rw [hlin, Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (hψz j l)]
      simp
  refine ⟨fun j => homClass (g' j), fun j => ⟨g' j, rfl, ?_⟩, fun ξ => ?_, fun a => ?_⟩
  · -- the null homotopy of the pullback
    choose v hv hvψ using fun i => GA.exists_classZero_eq (ψ j i)
    let u : GU.Index → A.obj.carrier := fun i =>
      if hi : ∃ l, σ l = i then (if hi.choose = j then 1 else 0) else v i
    have hu : ∀ i, u i ∈ A.obj.deg 0 := fun i => by
      by_cases hi : ∃ l, σ l = i
      · simp only [u, dif_pos hi]
        split_ifs
        exacts [SetLike.one_mem_graded A.obj.deg, zero_mem _]
      · simp only [u, dif_neg hi]
        exact hv i
    have huσ : ∀ l, u (σ l) = if l = j then 1 else 0 := fun l => by
      have hi : ∃ l', σ l' = σ l := ⟨l, rfl⟩
      simp only [u, dif_pos hi, hσ hi.choose_spec]
    have huψ : (fun i => GA.classZero (u i)) = ψ j := funext fun i => by
      by_cases hi : ∃ l, σ l = i
      · obtain ⟨l, rfl⟩ := hi
        have e := hψz j l
        rw [← (hσz l).1, GU.linearPart_gen, evalValues_single_one] at e
        rw [e, huσ]
        split_ifs
        exacts [map_one _, map_zero _]
      · exact (congrArg GA.classZero (dif_neg hi)).trans (hvψ i)
    let p : homCycles (differentials U) (valueModule (E.incl ≫ h)) (-1) :=
      ⟨_, comp_mem_homCycles (zero_add _) (mem_homCycles_restrictScalars (E.incl ≫ h) (g' j))
        (differentialsMap_mem_homCycles (E.incl ≫ h))⟩
    obtain ⟨s, hs, hsd, hsv⟩ := exists_homotopy_classValue GU GA (E.incl ≫ h) hexU hcU p u
      (fun i _ => hu i) fun i hi => by
        refine (classValue_pullback GA GU (E.incl ≫ h) (g' j) i).trans ?_
        have hmem : Finsupp.single i (1 : U.zeroHomology) ∈ GU.linearPiece 1 :=
          (GU.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne (by
            rintro rfl; exact hl hi)
        have e := hψ j _ hmem
        rw [linearComplexMap_single, map_one, one_smul, GU.linearD_single, one_smul] at e
        rw [huψ, hgv]
        exact e
    refine ⟨s, hs, fun x => DFunLike.congr_fun hsd x, fun l => ?_⟩
    rw [← (hσz l).1, hsv _ (hσz l).2, huσ]
  · -- the classes generate
    induction ξ using QuotientAddGroup.induction_on with
    | H g₀ =>
      obtain ⟨ψ₀, hψ₀⟩ := E.exists_coordinates GA GU h h₁ (classValue GA GA g₀.1) fun y => by
        rw [evalValues_id]
        exact linearCombination_classValue_linearD GA g₀ y
      let a : E.Index → A.zeroHomology := fun l =>
        evalValues GU (E.incl ≫ h) ψ₀ (GU.linearPart (z l).1)
      obtain ⟨ga, hga, ψa, hψa, hψaz⟩ := hcomb a
      refine ⟨a, hga.symm.trans (QuotientAddGroup.eq_iff_sub_mem.2 ?_)⟩
      have hsub : ∀ y, evalValues GA (𝟙 A) (classValue GA GA (ga - g₀).1) y =
          evalValues GA (𝟙 A) (classValue GA GA ga.1) y -
            evalValues GA (𝟙 A) (classValue GA GA g₀.1) y := fun y => by
        rw [show classValue GA GA (ga - g₀).1 =
          classValue GA GA ga.1 + -classValue GA GA g₀.1 from funext fun i =>
            (map_sub GA.classZero _ _).trans (sub_eq_add_neg _ _), evalValues_add, evalValues_neg,
          sub_eq_add_neg]
      obtain ⟨ω, hω⟩ := E.trivial_of_derivation GA GU hz h hgen hinj hsurj
        (classValue GA GA (ga - g₀).1) (fun y => by
          rw [evalValues_id]
          exact linearCombination_classValue_linearD GA (ga - g₀) y)
        (ψa - ψ₀) (fun x hx => by
          rw [hsub, hψa x hx, hψ₀ x hx, sub_eq_add_neg ψa, evalValues_add, evalValues_neg]
          abel) 0 fun l => by
          rw [sub_eq_add_neg ψa, evalValues_add, evalValues_neg, hψaz, Derivation.zero_apply,
            map_zero]
          exact add_neg_cancel _
      exact mem_homBoundaries_of_classValue GA GA (𝟙 A) hexA hcA (toValueModule (ga - g₀)) ω
        fun i hi => by
          have e := hω _ ((GA.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne
            (a := i) (b := (1 : A.zeroHomology)) (by rintro rfl; exact hl hi))
          rwa [evalValues_single_one, GA.linearD_single, one_smul] at e
  · -- the relations
    obtain ⟨ga, hga, ψa, hψa, hψaz⟩ := hcomb a
    rw [← hga]
    refine ⟨fun h0 => ?_, fun ⟨D, hD⟩ => (QuotientAddGroup.eq_zero_iff _).2 ?_⟩
    · obtain ⟨ω, hω⟩ := classValue_eq_of_mem_boundaries GA GA (f := 𝟙 A)
        (show (toValueModule ga).1 ∈ homBoundaries _ (valueModule (𝟙 A)) _ from
          AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 h0))
      obtain ⟨D, hD⟩ := E.exists_derivation_of_trivial GA GU hz h hgen hsurj₀
        (classValue GA GA ga.1) ω (fun y hy => evalValues_eq_of_gen GA (fun i _ => hω i) hy)
        ψa hψa
      exact ⟨D, fun l => by rw [← hψaz, hD, classZero_cycle]⟩
    · obtain ⟨ω, hω⟩ := E.trivial_of_derivation GA GU hz h hgen hinj hsurj
        (classValue GA GA ga.1) (fun y => by
          rw [evalValues_id]
          exact linearCombination_classValue_linearD GA ga y) ψa hψa D fun l => by
          rw [hψaz, hD, classZero_cycle]
      exact mem_homBoundaries_of_classValue GA GA (𝟙 A) hexA hcA (toValueModule ga) ω
        fun i hi => by
          have e := hω _ ((GA.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne
            (a := i) (b := (1 : A.zeroHomology)) (by rintro rfl; exact hl hi))
          rwa [evalValues_single_one, GA.linearD_single, one_smul] at e

end CellExtension

namespace DerivedFibrePresentation

variable {R : Type u} [CommRing R] [Algebra k R] {m : ℕ} {φ : Fin m → R}
  {A : {A : CommDGAlgCat.{u} k // IsSemifree A}} {θ : R →ₐ[k] A.1.zeroHomology}

/-- **The classes of the coordinates.** For a derived fibre of a smooth algebra they exist,
generate the classes of degree two, and their relations are spanned by the derivatives of the
equations. -/
theorem exists_coordinateClasses [IsNoetherianRing k] [Algebra.Smooth k R]
    (P : DerivedFibrePresentation φ A θ) :
    ∃ c : Fin m → DegreeTwoClass A.1, (∀ i, P.IsCoordinateClass i (c i)) ∧
      Function.Surjective (Fintype.linearCombination A.1.zeroHomology c) ∧
      LinearMap.ker (Fintype.linearCombination A.1.zeroHomology c) =
        Submodule.span A.1.zeroHomology
          (Set.range fun D : Derivation k R R => fun i => θ (D (φ i))) := by
  classical
  obtain ⟨GA⟩ := nonempty_of_isSemifree A.2
  obtain ⟨ι, o, v, deg, hv, ⟨b, hb⟩, σ, hσ, hval⟩ := P.equations_free
  let GU : FreeGenerators P.model.1 := ⟨ι, o, v, deg, hv, b, hb⟩
  let E := coordinateCells P.coordinates
  let : Fintype E.Index := inferInstanceAs (Fintype (ULift.{u} (Fin m)))
  have hdeg : ∀ j, E.degree j = 1 := fun _ => rfl
  let z : E.Index → P.model.1.zeroCycles := fun j => P.coordinates j.down
  have hz : ∀ j, E.total.obj.d (E.gen j) = E.incl.hom.toAlgHom (z j).1 :=
    fun j => d_gen_coordinateCells P.coordinates j.down
  have hinj := fun n b hb hdb => P.isHomologyBijective_cellMap.exists_deg_primitive n b hb hdb
  have hsurj := P.isHomologyBijective_cellMap.exists_deg_preimage
  have : Algebra.Smooth k P.model.1.zeroHomology := Algebra.Smooth.of_equiv P.iso.symm
  have := (inferInstance : Algebra.Smooth k P.model.1.zeroHomology).finitePresentation
  have : IsNoetherianRing P.model.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  have hU := Koszul.exists_linearDWith_eq_of_smooth GU
    fun q hq y hy hdy => P.vanishes q (by omega) ⟨hy, hdy⟩
  have h₁ : ∀ w : GU.LinearModule, (∀ i, GU.degree i ≠ 1 → w i = 0) → GU.linearD w = 0 →
      ∃ v : GU.LinearModule, (∀ i, GU.degree i ≠ 2 → v i = 0) ∧ GU.linearD v = w := by
    intro w hw hdw
    rw [← GU.linearDWith_self] at hdw ⊢
    exact hU P.model.1.zeroHomology le_rfl w hw hdw
  have hexU : IsExactAfterTensor GU := Amplitude.isExactAfterTensor GU
    fun N _ _ d hd => hU N (by omega)
  have hfinU : IsFiniteDegreeOne GU := ⟨0, Fin.elim0, fun j => j.elim0, fun w hw hdw => by
    obtain ⟨η, hη, hdη⟩ := h₁ w ((GU.mem_linearPiece).1 hw) hdw
    exact ⟨Fin.elim0, η, (GU.mem_linearPiece).2 hη, by simp [hdη]⟩⟩
  obtain ⟨nU, xU, hxU⟩ := exists_surjective_classMap (A := P.model.1)
  have hcU := Amplitude.exists_contraction GU xU hxU hexU hfinU
  obtain ⟨hexA, hfinA⟩ := P.isExactAfterTensor_and_isFiniteDegreeOne GA
  have : Algebra.FiniteType k A.1.zeroHomology :=
    P.finiteType_zeroHomology
  have : IsNoetherianRing A.1.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨nA, xA, hxA⟩ := exists_surjective_classMap (A := A.1)
  have hcA := Amplitude.exists_contraction GA xA hxA hexA hfinA
  have hf : E.incl ≫ P.cellMap = P.map := P.incl_cellMap
  have hmap : ∀ x, mapZeroHomology (E.incl ≫ P.cellMap) x = θ (P.iso x) := fun x => by
    rw [hf]
    refine Eq.trans ?_ (DFunLike.congr_fun P.map_class x).symm
    obtain ⟨y, rfl⟩ := toZeroHomology_surjective x
    rfl
  have hsurj₀ : Function.Surjective (mapZeroHomology (E.incl ≫ P.cellMap)) := fun y => by
    obtain ⟨r, hr⟩ := P.surjective_and_ker.1 y
    exact ⟨P.iso.symm r, by rw [hmap, AlgEquiv.apply_symm_apply, hr]⟩
  obtain ⟨c, hc, hspan, hrel⟩ := E.exists_coordinateClasses GA GU hdeg hz P.cellMap P.cellMap_gen
    hinj hsurj hexA hcA hexU hcU h₁ hsurj₀ (fun j => σ j.down)
    (fun i j e => ULift.down_injective (hσ e)) fun j => hval j.down
  have hcomb : ∀ a : Fin m → A.1.zeroHomology,
      Fintype.linearCombination A.1.zeroHomology (fun i => c (ULift.up i)) a =
        Fintype.linearCombination A.1.zeroHomology c fun j => a j.down := fun a => by
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
    exact (Equiv.sum_comp (Equiv.ulift.{u}.symm : Fin m ≃ ULift.{u} (Fin m))
      (fun j => a j.down • c j))
  refine ⟨fun i => c (ULift.up i), fun i => ?_, fun ξ => ?_, ?_⟩
  · obtain ⟨g, hg, hs⟩ := hc (ULift.up i)
    rw [hf] at hs
    obtain ⟨s, hs, hsd, hst⟩ := hs
    refine ⟨g, hg, s, hs, hsd, fun l => (hst (ULift.up l)).trans ?_⟩
    by_cases e : l = i
    · rw [if_pos e, if_pos (congrArg ULift.up e)]
    · rw [if_neg e, if_neg fun e' => e (ULift.up_inj.1 e')]
  · obtain ⟨a, ha⟩ := hspan ξ
    exact ⟨fun i => a (ULift.up i), (hcomb _).trans ha⟩
  · have hφ : ∀ l, P.iso (P.model.1.toZeroHomology (P.coordinates l)) = φ l := P.equations_class
    refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨D, hD⟩ := (hrel _).1 ((hcomb a).symm.trans ha)
      let D' : Derivation k R R := Derivation.mk'
        (P.iso.toLinearMap ∘ₗ D.toLinearMap ∘ₗ P.iso.symm.toLinearMap) fun x y => by
          simp
      refine Submodule.subset_span ⟨D', funext fun l => ?_⟩
      show θ (P.iso (D (P.iso.symm (φ l)))) = a l
      rw [← hφ l, AlgEquiv.symm_apply_apply, ← hmap]
      exact (hD (ULift.up l)).symm
    · rintro _ ⟨D, rfl⟩
      refine (hcomb _).trans ((hrel _).2 ⟨Derivation.mk'
        (P.iso.symm.toLinearMap ∘ₗ D.toLinearMap ∘ₗ P.iso.toLinearMap) fun x y => by simp,
        fun l => ?_⟩)
      show θ (D (φ l.down)) = mapZeroHomology (E.incl ≫ P.cellMap)
        (P.iso.symm (D (P.iso (P.model.1.toZeroHomology (P.coordinates l.down)))))
      rw [hmap, AlgEquiv.apply_symm_apply, hφ]

end DerivedFibrePresentation

end DerivedGeometry
