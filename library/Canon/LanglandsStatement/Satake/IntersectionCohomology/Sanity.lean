import Canon.ClassicalLanglands.DModule.IntermediateExtension.Sanity
import Canon.ClassicalLanglands.GrassmannianOrbit.Sanity
import Canon.LanglandsStatement.Satake.Category.Sanity
import Canon.LanglandsStatement.Satake.IntersectionCohomology
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.LanglandsSatake.GLTwoCentralPoint
import Canon.Lemmas.LanglandsSatake.GLTwoMinuscule
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.LanglandsStatement.Satake.LevelZeroCell
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation
import Canon.Lemmas.LanglandsStatement.TrivialGroupPoint
import Canon.Lemmas.SatakeTheory.SchubertNotions.GLTwoBoundary
import Canon.Lemmas.SatakeCategory.PushforwardIntermediate

/-!
# Tests of intersection cohomology modules

`IC_l` lives on the Schubert variety, its cell is in that variety, and for the trivial group
`IC_0` is the structure sheaf of the point and is not zero; at level zero this holds for every
group. For a connected reductive group `IC_l` exists at each level of `t^l`, is simple and unique,
is the push-forward of the functions of the orbit near the orbit, is zero near no point of it,
passes to the next level, and differs for different `l`; the closed points of the cell are the
points of the orbit, whatever the realisation and level. For `GL₂` at level one `IC_(1,0)` is the
push-forward of the functions of a smooth closed subvariety with more than one point, off which
the point of the identity lies; it is not `IC_0` and the functions of the ambient are not
`IC_(1,0)`; `IC_(1,1)` is the delta module at the point of `t^(1,1)`. The point of the identity is
in the Schubert variety of `(1, -1)` but not in its cell, `IC_(1,-1)` does not vanish near it, and
at level zero `(1, -1)` has no intersection cohomology module.

`IC_l` is equivariant and constant along each orbit, and the sum of `IC_l` with `IC_m` for a smaller
dominant `m` is not `IC_l`.
-/

noncomputable section

namespace LanglandsStatement.Satake.IntersectionCohomologyTests

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands MatrixRealisation
  TrivialGroup TopologicalSpace
open scoped ZeroObject

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

omit [CharZero k] in
/-- The cell lies in the Schubert variety. -/
theorem schubertCell_subset (N : ℕ) (l : X →+ ℤ) :
    ρ.schubertCell P N l ⊆ ρ.schubertVariety P N l :=
  Set.sdiff_subset

omit [CharZero k] in
/-- A point of the closure of the orbit that is not in the orbit is not in the cell. -/
theorem notMem_schubertCell {N : ℕ} {l : X →+ ℤ} {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hc : loopQuotientPoint k H (CommAlgCat.of k k) g ∈
      @closure _ (zariskiTopologyPoints (loopQuotient k H)) (P.arcOrbit l))
    (hn : loopQuotientPoint k H (CommAlgCat.of k k) g ∉ P.arcOrbit l) :
    ρ.loopClosedPoint N g ∉ ρ.schubertCell P N l :=
  fun h => h.2 (subset_closure ⟨g, ⟨hg, hc, hn⟩, rfl⟩)

/-- `IC_l` vanishes outside the Schubert variety. -/
theorem isZeroOn_compl (N : ℕ) (l : X →+ ℤ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    (h : ρ.IsIntersectionCohomology P N l M) :
    IsZeroOn M ⟨(ρ.schubertVariety P N l)ᶜ, isClosed_closure.isOpen_compl⟩ :=
  fun V hV => h.2.2.1 V fun _ hx hc =>
    hV hx (closure_minimal (schubertCell_subset ρ P N l) isClosed_closure hc)

/-- For a connected reductive group and dominant `l` the closed points of the cell are those of the
loops of level `N` in the orbit. -/
theorem schubertCell_closedPoints [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (N : ℕ) {l : X →+ ℤ} (hl : P.IsDominant l) :
    ρ.schubertCell P N l ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.loopClosedPoint N '' {g | ρ.IsBounded N g ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l} :=
  ρ.schubertCell_inter_closedPoints hG P hl

end General

section Reductive

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ} {l m : X →+ ℤ}
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- `IC_l` exists at each level of `t^l` and is simple. -/
theorem exists_isSimple (hl : P.IsDominant l) (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ A, ρ.IsIntersectionCohomology P N l A ∧ IsSimpleDModule A :=
  have ⟨A, hA⟩ := ρ.exists_isIntersectionCohomology hG P hl hb
  ⟨A, hA, IsIntersectionCohomology.isSimpleDModule hG P ρ hl hA⟩

/-- `IC_l` is unique up to isomorphism and differs from `IC_m` for `m ≠ l`. -/
theorem nonempty_iso_iff (hl : P.IsDominant l) (hm : P.IsDominant m)
    (hM : ρ.IsIntersectionCohomology P N l M) (hM' : ρ.IsIntersectionCohomology P N m M') :
    Nonempty (M ≅ M') ↔ l = m :=
  ⟨fun ⟨e⟩ => IsIntersectionCohomology.eq_of_iso hG P ρ hl hm hM hM' e, by
    rintro rfl
    exact IsIntersectionCohomology.nonempty_iso hG P ρ hl hM hM'⟩

/-- The push-forward of `IC_l` to the next level is `IC_l`. -/
theorem next_level (hM : ρ.IsIntersectionCohomology P N l M) :
    ρ.IsIntersectionCohomology P (N + 1) l
      ((pushforwardDModule (ρ.ambientInclusion N k)).obj M) :=
  IsIntersectionCohomology.pushforwardDModule hG P ρ hM

/-- `IC_l` is zero near no point of the orbit. -/
theorem not_isZeroOn (hl : P.IsDominant l) (hM : ρ.IsIntersectionCohomology P N l M)
    {x : (ρ.latticeAmbient N k).left} (hx : x ∈ ρ.schubertCell P N l)
    {V : (ρ.latticeAmbient N k).left.Opens} (hV : x ∈ V) : ¬ IsZeroOn M V := by
  intro h
  have h' : IsZeroOn M ⟨((V : Set (ρ.latticeAmbient N k).left)ᶜ)ᶜ,
      V.isOpen.isClosed_compl.isOpen_compl⟩ := fun W hW =>
    h W fun y hy => not_not.1 (hW hy)
  exact hM.2.subset_of_isZeroOn (ρ.isLocallyClosed_schubertCell P l)
    (ρ.isIrreducible_schubertCell hG P hl hM.1) V.isOpen.isClosed_compl h' hx hV

/-- Near the orbit `IC_l` is the push-forward of the functions of the orbit, which is smooth. -/
theorem structure_on_orbit (hl : P.IsDominant l) (hM : ρ.IsIntersectionCohomology P N l M) :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ ρ.latticeAmbient N k) (_ : Smooth Z.hom)
      (_ : IsImmersion f.left), Set.range f.left = ρ.schubertCell P N l ∧
        ∀ x ∈ ρ.schubertCell P N l, ∃ V : (ρ.latticeAmbient N k).left.Opens, x ∈ V ∧
          Nonempty (M.over V ≅ ((pushforwardDModule f).obj (structureModule Z)).over V) := by
  obtain ⟨Z, f, hZ, hf, hr⟩ := ρ.exists_smooth_immersion_schubertCell hG P (N := N) hl
  refine ⟨Z, f, hZ, hf, hr, fun x hx => ?_⟩
  have := hZ
  have := hf
  obtain ⟨V, hxV, -, e⟩ := exists_iso_over_pushforward f (M := M) (by rw [hr]; exact hM.2)
    (x := x) (subset_coborder (hr.ge hx))
  exact ⟨V, hxV, e⟩

/-- The closed points of the cell are the points of the orbit, for every realisation and level
of `t^l`. -/
theorem closedPoints_equiv_orbit (hl : P.IsDominant l) (hb : ρ.IsBounded N (P.loopPoint l)) :
    Nonempty (↥(ρ.schubertCell P N l ∩ closedPoints (ρ.latticeAmbient N k).left) ≃
      ↥(P.arcOrbit l)) := by
  rw [ρ.schubertCell_inter_closedPoints hG P hl]
  choose g hg hgq using fun q : ↥(P.arcOrbit l) => ρ.exists_isBounded_of_mem_closure hG P
    (N := N) ((ρ.schubertPoints_nonempty_iff P).2 hb)
    (@subset_closure _ (zariskiTopologyPoints (loopQuotient k H)) (P.arcOrbit l) _ q.2)
  refine ⟨(Equiv.ofBijective
    (fun q : ↥(P.arcOrbit l) => (⟨ρ.loopClosedPoint N (g q), g q,
      ⟨hg q, by rw [hgq]; exact q.2⟩, rfl⟩ : ↥(ρ.levelPoints N (P.arcOrbit l))))
    ⟨fun q q' h => ?_, ?_⟩).symm⟩
  · refine Subtype.ext ?_
    rw [← hgq q, ← hgq q']
    exact (ρ.loopClosedPoint_eq_iff_class hG P (hg q) (hg q')).1 (congrArg Subtype.val h)
  · rintro ⟨_, g', ⟨hg', hgo⟩, rfl⟩
    refine ⟨⟨_, hgo⟩, Subtype.ext ?_⟩
    exact (ρ.loopClosedPoint_eq_iff_class hG P (hg _) hg').2 (hgq _)

end Reductive

section Trivial

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- The cell of the trivial group is the whole point. -/
theorem trivial_schubertCell (N : ℕ) :
    (emptyRealisation k).schubertCell (TrivialGroup.borelTorus k) N 0 = Set.univ := by
  have := subsingleton_emptyAmbient k N
  have h1 : ∀ g : LoopGroup k k k,
      loopQuotientPoint k k (CommAlgCat.of k k) g ∈ (TrivialGroup.borelTorus k).arcOrbit 0 :=
    fun g => ⟨1, congrArg _ (Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _)))⟩
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x ((emptyRealisation k).loopClosedPoint N 1)]
  refine ⟨subset_closure ⟨1, ⟨fun j => j.elim0, h1 1⟩, rfl⟩, ?_⟩
  rw [Set.eq_empty_of_forall_notMem (s := (emptyRealisation k).levelPoints N _) (by
    rintro _ ⟨g, hg, -⟩; exact hg.2.2 (h1 g)), closure_empty]
  exact Set.notMem_empty _

variable [CharZero k]

/-- For the trivial group `IC_0` is the structure sheaf, and it is not zero. -/
theorem trivial_isIntersectionCohomology (N : ℕ) :
    (emptyRealisation k).IsIntersectionCohomology (TrivialGroup.borelTorus k) N 0
        (structureModule ((emptyRealisation k).latticeAmbient N k)) ∧
      ¬ ∀ M, IsZeroOn M ⊤ →
        (emptyRealisation k).IsIntersectionCohomology (TrivialGroup.borelTorus k) N 0 M := by
  have := subsingleton_emptyAmbient k N
  have : Nonempty ((emptyRealisation k).latticeAmbient N k).left :=
    ⟨(emptyRealisation k).loopClosedPoint N 1⟩
  have ht : IsTerminal ((emptyRealisation k).latticeAmbient N k) :=
    IsTerminal.ofUniqueHom (fun Y => Pi.lift fun j => j.elim0)
      fun Y m => Pi.hom_ext _ _ fun j => j.elim0
  let e := ht.uniqueUpToIso (Over.mkIdTerminal (X := Spec (CommRingCat.of k)))
  have hiso : IsIso ((emptyRealisation k).latticeAmbient N k).hom := by
    rw [← Over.w e.hom]
    have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
    exact inferInstanceAs (IsIso (e.hom.left ≫ 𝟙 _))
  have : IsReduced ((emptyRealisation k).latticeAmbient N k).left :=
    isReduced_of_isOpenImmersion ((emptyRealisation k).latticeAmbient N k).hom
  refine ⟨⟨fun j => j.elim0, ?_⟩, fun h => ?_⟩
  · rw [trivial_schubertCell]
    refine IntermediateExtensionTests.isIntermediateExtension_univ ?_
    have : SmoothOfRelativeDimension 0 ((emptyRealisation k).latticeAmbient N k).hom :=
      inferInstance
    refine (isHolonomicDModule_iff_of_pureDimension
      (dimensionLocus_eq_top_of_smoothOfRelativeDimension 0)).2
      ⟨HolonomicTests.isCoherent_structureModule _, Or.inr ?_⟩
    rw [IsHomeomorph.topologicalKrullDim_eq _
      (CharacteristicVarietyTests.isHomeomorph_projection_structureModule _)]
    refine le_antisymm
      (topologicalKrullDim_zero_of_discreteTopology
        ((emptyRealisation k).latticeAmbient N k).left) ?_
    exact @Order.krullDim_nonneg (IrreducibleCloseds ((emptyRealisation k).latticeAmbient N k).left)
      _ ⟨⟨Set.univ, ⟨Set.univ_nonempty, fun u v _ _ ⟨x, _, hx⟩ ⟨y, _, hy⟩ =>
        ⟨x, trivial, hx, Subsingleton.elim y x ▸ hy⟩⟩, isClosed_univ⟩⟩
  · have hz : IsZero (0 : SheafOfModules.{u}
        (differentialOperatorSheaf ((emptyRealisation k).latticeAmbient N k))) := isZero_zero _
    have h0 : IsZeroOn (0 : SheafOfModules.{u}
        (differentialOperatorSheaf ((emptyRealisation k).latticeAmbient N k))) ⊤ := fun V _ =>
      subsingleton_of_forall_eq 0 fun s => congr(($(hz.eq_of_src (𝟙 _) 0)).val.app (Opposite.op V) s)
    exact IntermediateExtensionTests.not_of_isZeroOn h0 (trivial_schubertCell k N ▸ (h _ h0).2)

end Trivial

section LevelZero

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- At level zero the cell of the base point is the whole ambient, for every group. -/
theorem schubertCell_zero : ρ.schubertCell P 0 0 = Set.univ := by
  have := ρ.isIso_latticeAmbient_zero_hom k
  have := CategoryTests.subsingleton_of_isIso (ρ.latticeAmbient 0 k)
  refine Set.eq_univ_of_forall fun x => ?_
  rw [Subsingleton.elim x (ρ.loopClosedPoint 0 1)]
  refine ⟨SchubertVarietyTests.base_mem ρ P 0, ?_⟩
  rw [Set.eq_empty_of_forall_notMem (s := ρ.levelPoints 0 _) (by
    rintro _ ⟨g, hg, -⟩
    refine hg.2.2 ?_
    rw [ρ.class_eq_base_of_isBounded_zero hg.1]
    exact ⟨1, by simp [SchubertVarietyTests.loopPoint_zero]⟩), closure_empty]
  exact Set.notMem_empty _

variable [CharZero k]

/-- At level zero `IC_0` is the structure sheaf of the base point, for every group. -/
theorem isIntersectionCohomology_zero :
    ρ.IsIntersectionCohomology P 0 0 (structureModule (ρ.latticeAmbient 0 k)) := by
  have := ρ.isIso_latticeAmbient_zero_hom k
  refine ⟨?_, ?_⟩
  · rw [SchubertVarietyTests.loopPoint_zero, ← map_one (ArcGroup.toLoopGroup k H k)]
    intro j a b n hn
    have : n < 0 := by simpa using hn
    constructor <;> exact (PowerSeries.coeff_coe _ n).trans (if_pos this)
  · rw [schubertCell_zero]
    exact IntermediateExtensionTests.isIntermediateExtension_univ
      (CategoryTests.isHolonomic_of_isIso _)

end LevelZero

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

variable (k : Type) [Field k] [IsAlgClosed k]

/-- For `GL₂` the point of the identity is on the boundary of the cell of `(1, -1)`. -/
theorem glTwo_basePoint :
    (standard k).loopClosedPoint 1 1 ∈ (standard k).schubertVariety (glTwo k) 1 cochar ∧
      (standard k).loopClosedPoint 1 1 ∉ (standard k).schubertCell (glTwo k) 1 cochar :=
  ⟨basePoint_mem_schubertVariety k,
    notMem_schubertCell _ _ (isBounded_one k) (base_mem_closure_arcOrbit k)
      (base_notMem_arcOrbit k)⟩

variable [CharZero k]

omit [CharZero k] in
/-- `t^(1,0)` has level one. -/
theorem glTwo_isBounded_fst :
    (standard k).IsBounded 1 ((glTwo k).loopPoint (AddMonoidHom.fst ℤ ℤ)) :=
  LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by fin_cases i <;> simp [e]

/-- `(1, 0)` is dominant. -/
theorem glTwo_isDominant_fst : (glTwo k).IsDominant (AddMonoidHom.fst ℤ ℤ) :=
  (LanglandsSatake.glTwo_isDominant_iff k _).2 (by simp)

/-- The cell of `(1, 0)` at level one has the two different points of `t^(1,0)` and `t^(0,1)`. -/
theorem glTwo_two_points :
    let p := (standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.fst ℤ ℤ))
    let q := (standard k).loopClosedPoint 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ))
    p ≠ q ∧ p ∈ (standard k).schubertCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) ∧
      q ∈ (standard k).schubertCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hs : (standard k).IsBounded 1 ((glTwo k).loopPoint (AddMonoidHom.snd ℤ ℤ)) :=
    LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by fin_cases i <;> simp [e]
  have hpts := (standard k).schubertCell_inter_closedPoints hG (glTwo k) (N := 1)
    (glTwo_isDominant_fst k)
  refine ⟨fun h => absurd (DFunLike.congr_fun (LanglandsSatake.glTwo_grassmannianPoint_injective k
    (((standard k).loopClosedPoint_eq_iff_class hG (glTwo k) (glTwo_isBounded_fst k) hs).1 h))
      (1, 0)) (by simp),
    (hpts.superset ?_).1, (hpts.superset ?_).1⟩
  · exact ⟨_, ⟨glTwo_isBounded_fst k,
      HopfAlgebra.GrassmannianOrbitSanity.point_mem_arcOrbit _ _⟩, rfl⟩
  · exact ⟨_, ⟨hs, HopfAlgebra.GrassmannianOrbitSanity.point_snd_mem_arcOrbit_fst k⟩, rfl⟩

/-- The Schubert variety of the minuscule `(1, 0)` at level one is its cell and misses the point
of the identity. -/
theorem glTwo_minuscule_variety :
    (standard k).schubertVariety (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) =
        (standard k).schubertCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) ∧
      (standard k).loopClosedPoint 1 1 ∉
        (standard k).schubertVariety (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  have hd := glTwo_isDominant_fst k
  obtain ⟨s, hs, heq⟩ := (standard k).exists_finset_schubertVariety_eq hG (glTwo k) (N := 1) hd
    (((standard k).schubertPoints_nonempty_iff _).2 (glTwo_isBounded_fst k))
  have hv : (standard k).schubertVariety (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) =
      (standard k).schubertCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) := by
    refine subset_antisymm (fun x hx => ?_) (schubertCell_subset _ _ _ _)
    rw [heq] at hx
    obtain ⟨ν, hν, hxν⟩ := Set.mem_iUnion₂.1 hx
    rwa [LanglandsSatake.eq_fst_of_dominanceLE k ((hs ν).1 hν).1 ((hs ν).1 hν).2] at hxν
  refine ⟨hv, fun h => ?_⟩
  obtain ⟨g, ⟨hg, hgo⟩, hge⟩ := ((standard k).schubertCell_inter_closedPoints hG (glTwo k) hd).subset
    ⟨hv.subset h, (standard k).isClosed_loopClosedPoint 1⟩
  have hc := ((standard k).loopClosedPoint_eq_iff_class hG (glTwo k) hg (isBounded_one k)).1 hge
  obtain ⟨a, ha⟩ := hc ▸ hgo
  refine HopfAlgebra.GrassmannianOrbitSanity.point_fst_notMem_arcOrbit_zero k ⟨a⁻¹, ?_⟩
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  refine loopQuotientPoint_ground_eq_iff.2 ⟨b⁻¹, ?_⟩
  rw [HopfAlgebra.GrassmannianOrbitSanity.loopPoint_zero, map_inv, map_inv, hb]
  group

/-- At level one `IC_(1,0)` is the push-forward of the functions of a smooth closed subvariety,
the orbit. -/
theorem glTwo_minuscule :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ (standard k).latticeAmbient 1 k)
      (_ : IsClosedImmersion f.left) (_ : Smooth Z.hom),
      Set.range f.left = (standard k).schubertCell (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) ∧
      (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ)
        ((pushforwardDModule f).obj (structureModule Z)) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨Z, f, hZ, hf, hr⟩ := (standard k).exists_smooth_immersion_schubertCell hG (glTwo k)
    (N := 1) (glTwo_isDominant_fst k)
  have hcl : IsClosedImmersion f.left := by
    refine IsClosedImmersion.of_isPreimmersion f.left ?_
    rw [hr, ← (glTwo_minuscule_variety k).1]
    exact isClosed_closure
  refine ⟨Z, f, hcl, hZ, hr, glTwo_isBounded_fst k, ?_⟩
  rw [← hr, ← Set.image_univ]
  exact (IntermediateExtensionTests.isIntermediateExtension_univ
    isHolonomicDModule_structureModule).pushforwardDModule f isOpen_univ.isLocallyClosed

/-- At level one `IC_0` is not `IC_(1,0)`, nor are the functions of the ambient. -/
theorem glTwo_not_fst :
    (∀ M, (standard k).IsIntersectionCohomology (glTwo k) 1 0 M →
      ¬ (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ) M) ∧
    ¬ (standard k).IsIntersectionCohomology (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ)
      (structureModule ((standard k).latticeAmbient 1 k)) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  refine ⟨fun M h0 h1 => ?_, fun h => ?_⟩
  · have he := (nonempty_iso_iff hG _ _ ((LanglandsSatake.glTwo_isDominant_iff k 0).2 le_rfl)
      (glTwo_isDominant_fst k) h0 h1).1 ⟨Iso.refl M⟩
    simpa using DFunLike.congr_fun he (1, 0)
  · let W : ((standard k).latticeAmbient 1 k).left.Opens :=
      ⟨((standard k).schubertVariety (glTwo k) 1 (AddMonoidHom.fst ℤ ℤ))ᶜ,
        isClosed_closure.isOpen_compl⟩
    have : Nonempty W := ⟨⟨_, (glTwo_minuscule_variety k).2⟩⟩
    have : Subsingleton Γ(((standard k).latticeAmbient 1 k).left, W) :=
      isZeroOn_compl _ _ _ _ _ h W le_rfl
    exact not_nontrivial Γ(((standard k).latticeAmbient 1 k).left, W) inferInstance

/-- The central `(1, 1)` at level one has as intersection cohomology module the push-forward of
the functions of the point of `t^(1,1)`. -/
theorem glTwo_central :
    ∃ (Z : Over (Spec (CommRingCat.of k))) (f : Z ⟶ (standard k).latticeAmbient 1 k)
      (_ : IsClosedImmersion f.left) (_ : Smooth Z.hom),
      Set.range f.left = {(standard k).loopClosedPoint 1
        ((glTwo k).loopPoint (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ))} ∧
      (standard k).IsIntersectionCohomology (glTwo k) 1
        (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)
        ((pushforwardDModule f).obj (structureModule Z)) := by
  let l : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ
  have hb : (standard k).IsBounded 1 ((glTwo k).loopPoint l) :=
    LanglandsSatake.isBounded_glTwo_loopPoint k 1 fun i => by fin_cases i <;> simp [l, e]
  have hl : l (1, 0) = l (0, 1) := by simp [l]
  obtain ⟨Z, f, hZ, hf, hr⟩ :=
    LanglandsSatake.exists_closedImmersion_point (standard k) 1 ((glTwo k).loopPoint l)
  refine ⟨Z, f, hf, hZ, hr, hb, ?_⟩
  have hcell : (standard k).schubertCell (glTwo k) 1 l = f.left '' Set.univ := by
    rw [Set.image_univ, hr, schubertCell, LanglandsSatake.glTwo_central_variety k hl hb,
      LanglandsSatake.glTwo_central_boundary k hl, closure_empty, Set.sdiff_empty]
  rw [hcell]
  exact (IntermediateExtensionTests.isIntermediateExtension_univ
    isHolonomicDModule_structureModule).pushforwardDModule f isOpen_univ.isLocallyClosed

/-- At level zero `(1, -1)` has no intersection cohomology module. -/
theorem glTwo_not_isIntersectionCohomology_zero
    (M : SheafOfModules.{0} (differentialOperatorSheaf ((standard k).latticeAmbient 0 k))) :
    ¬ (standard k).IsIntersectionCohomology (glTwo k) 0 cochar M := fun h => by
  have h1 := (h.1 0 1 1 (-1) (by norm_num)).1
  rw [show ((glTwo k).loopPoint cochar).val.ofConv ((standard k).coeff 0 1 1) = _ from
    GLTwoSchubert.loopPoint_matrix k cochar 1 1] at h1
  simp [cochar, e] at h1

end GLTwo

section Strata

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X) {N : ℕ} {l m : X →+ ℤ}
  {M L : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

include hG

/-- `IC_l` is equivariant: it is an object of the Satake category at its level. -/
theorem isSatakeModule (hl : P.IsDominant l) (hM : ρ.IsIntersectionCohomology P N l M) :
    ρ.IsSatakeModule P N M :=
  IsIntersectionCohomology.isSatakeModule hG P ρ hl hM

/-- `IC_l` is constant along each orbit: an automorphism of the ambient that carries the point of
`t^m` to a given point of its orbit carries `IC_l` to itself. -/
theorem constant_on_orbits (hl : P.IsDominant l) (hM : ρ.IsIntersectionCohomology P N l M)
    {y : (ρ.latticeAmbient N k).left} (hy : y ∈ ρ.schubertPoints P N m) :
    ∃ φ : ρ.latticeAmbient N k ≅ ρ.latticeAmbient N k,
      φ.hom.left (ρ.loopClosedPoint N (P.loopPoint m)) = y ∧
        Nonempty (M ≅ (transportModules φ).obj M) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨-, φ, hφ⟩ := ρ.exists_jetTranslation_of_mem_schubertPoints N P hy
  exact ⟨_, hφ, ρ.nonempty_iso_transport_jetTranslation N φ (isSatakeModule hG ρ P hl hM).2.2
    hM.2.1.1.1⟩

/-- For dominant `m < l` the sum of `IC_l` and `IC_m` is an object of the Satake category that is
not `IC_l`, though it is the push-forward of the functions of the orbit of `l` near that orbit. -/
theorem not_biprod (hm : P.IsDominant m) (hl : P.IsDominant l) (hle : P.DominanceLE m l)
    (hne : m ≠ l) (hM : ρ.IsIntersectionCohomology P N l M)
    (hL : ρ.IsIntersectionCohomology P N m L) :
    ρ.IsSatakeModule P N (M ⊞ L) ∧ ¬ ρ.IsIntersectionCohomology P N l (M ⊞ L) :=
  have h := SatakeTheory.clauses_intersectionCohomology_biprod hG P ρ hm hl hle hne hM hL
  ⟨h.1, h.2.2.2⟩

end Strata

section GLTwo

open HopfAlgebra.GLTwoBorelTorus GLTwoSchubert

/-- For `GL₂` at level one the orbit of `(1, -1)` is not closed: the point of the identity is not in
its cell, but `IC_(1,-1)` does not vanish near it; and `IC_0` lives there too. -/
theorem glTwo_cochar (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    (standard k).loopClosedPoint 1 1 ∉ (standard k).schubertCell (glTwo k) 1 cochar ∧
    ∃ M L, (standard k).IsIntersectionCohomology (glTwo k) 1 cochar M ∧
      (standard k).IsIntersectionCohomology (glTwo k) 1 0 L ∧
      (∀ V, (standard k).loopClosedPoint 1 1 ∈ V → ¬ IsZeroOn M V) ∧
      ¬ (standard k).IsIntersectionCohomology (glTwo k) 1 cochar (M ⊞ L) := by
  have := LanglandsSatake.connectedSpace_glTwo k
  have hG := LanglandsSatake.isReductive_glTwo k
  obtain ⟨h0, hc, hle, hne, hb⟩ := SatakeTheory.glTwo_zero_lt_cochar k
  obtain ⟨M, L, hM, hL, -, h⟩ := SatakeTheory.exists_intersectionCohomology_glTwo k
  refine ⟨(glTwo_basePoint k).2, M, L, hM, hL, fun V hV h0 => ?_, h⟩
  obtain ⟨x, hxV, hx⟩ := mem_closure_iff.1
    ((SatakeTheory.closure_schubertCell hG (glTwo k) (standard k) hc).ge (glTwo_basePoint k).1)
    V V.isOpen hV
  exact not_isZeroOn hG _ _ hc hM hx hxV h0

end GLTwo

end LanglandsStatement.Satake.IntersectionCohomologyTests

end
