import Canon.CobordismProgram.Excision.Proofs.GammaPart
import Canon.CobordismProgram.Excision.Proofs.Invariance
import Canon.CobordismProgram.MadsenTillmann.Proofs.Parts
import Canon.CobordismProgram.SphereGamma.Proofs.Grouplike
import Canon.CobordismProgram.SphereGamma.Proofs.Special
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.CobordismLow.CW.Finite

/-!
# The family of the infinite loop spaces of the parts of the Madsen–Tillmann spectrum

For every subset `T` of the base the simplices of the Γ-space of the Madsen–Tillmann spectrum
with values over `T` form a subdiagram, the Γ-space of the part over `T`. It is monotone, turns
intersections into intersections, is exhausted by the finite subcomplexes, compact sets of a
Thom space lying over finitely many cells, and its members are grouplike special.

## Main definitions

* `CobordismProgram.Excision.thomFamily θ j T`, `thomFamilyIso θ j T`.

## Main results

* `CobordismProgram.Excision.thomFamily_mono`, `thomFamily_inter`
* `CobordismProgram.Excision.iUnion_thomFamily_cellUnion`
* `CobordismProgram.Excision.isGrouplikeSpecial_gammaDiagram`,
  `isGrouplikeSpecial_thomFamily`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Topology
open HigherCat CobordismLow CobordismProgram.StableGluing CobordismProgram.MadsenTillmann
open Topology.RelCWComplex (cell openCell disjoint_openCell_of_ne)

noncomputable section

namespace CobordismProgram.Excision

/-- The Γ-space of an infinite loop space is grouplike special, as a diagram. -/
theorem isGrouplikeSpecial_gammaDiagram (E : SequentialSpectrum.{0}) :
    IsGrouplikeSpecial (gammaDiagram E) := by
  have hD := isSegalSpecial_infiniteLoopGamma E
  have h : IsGrouplikeTarget (constantTarget 0 (infiniteLoopGamma E)) :=
    ⟨isTarget_constantTarget hD 0, fun x => by
      obtain ⟨y, p, e, h₀, h₁, h₂⟩ := isInvertibleObj_infiniteLoopGamma E x
      have key : ∀ {a b : ((infiniteLoopGamma E).obj (1 : ℕ)) _⦋0⦌},
          IsEquivalentObj ((constantTarget 1 (infiniteLoopGamma E)).obj (1 : ℕ)) a b →
            SSet.π₀.mk a = SSet.π₀.mk b := fun h =>
        (isEquivalentObj_iff_of_isCompleteNFoldSegal
          ((isSymmetricMonoidalComplete_constantTarget hD 1).2 _) _ _).1 h
      exact ⟨y, p, e, key h₀, key h₁, key h₂⟩⟩
  exact h.of_isWeakEquivalence
    (β := (show constantTarget 0 (infiniteLoopGamma E) ⟶ kanModel (gammaDiagram E) from
        { app := fun m =>
            { app := fun k => kanReplacementUnit.app ((gammaDiagram E).obj (m, k))
              naturality := fun k k' f => by
                refine ((congrArg (· ≫ _) ?_).trans (kanReplacementUnit.naturality _))
                exact ((infiniteLoopGamma E).map_id m).symm }
          naturality := fun m m' g => NatTrans.ext (funext fun k =>
            kanReplacementUnit.naturality _) }))
    (fun m k => isWeakEquivalence_kanReplacementUnit_app _)
    fun _ => kanComplex_kanReplacement_obj _

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d)) (j : ℕ)

/-- The simplices of the Γ-space of the Madsen–Tillmann spectrum with values over a subset. -/
def thomFamily (T : Set X) : Local.Sub (gammaDiagram (spectrumShift (madsenTillmann θ) j)) :=
  gammaPart (fun k => part θ T (j + k)) (fun _ => base_mem_part θ T _)
    fun _ t _ h => structFun_mem_part θ t h

/-- The member over a subset is the Γ-space of the part over it. -/
def thomFamilyIso (T : Set X) :
    gammaDiagram (partSpectrum θ j T) ≅ (thomFamily θ j T).toDiagram :=
  gammaPartIso _ _ _

/-- The identification commutes with the inclusions of bigger subsets. -/
theorem gammaDiagramMap_partMono_comp {S T : Set X} (h : S ⊆ T) :
    gammaDiagramMap (partMono θ j h) ≫ (thomFamilyIso θ j T).hom =
      (thomFamilyIso θ j S).hom ≫
        Local.Sub.homOfLE (gammaPart_mono fun k => part_mono θ h (j + k)) :=
  gammaDiagramMap_restrictMono_comp _

/-- The family is monotone. -/
theorem thomFamily_mono : Monotone (thomFamily θ j) :=
  fun _ _ h => gammaPart_mono fun k => part_mono θ h (j + k)

/-- The family keeps intersections. -/
theorem thomFamily_inter (S T : Set X) :
    thomFamily θ j (S ∩ T) = Local.Sub.inter (thomFamily θ j S) (thomFamily θ j T) :=
  gammaPart_inter fun k => part_inter θ S T (j + k)

/-- The members are grouplike special. -/
theorem isGrouplikeSpecial_thomFamily (T : Set X) :
    IsGrouplikeSpecial (thomFamily θ j T).toDiagram :=
  (isGrouplikeSpecial_congr (thomFamilyIso θ j T).hom fun _ => isWeakEquivalence_of_isIso _).1
    (isGrouplikeSpecial_gammaDiagram _)

section Exhaust

variable [T2Space X] [CWComplex (univ : Set X)]

/-- A compact subset of a Thom space lies over a finite subcomplex of the base. -/
theorem exists_isClosedCells_subset_part {n : ℕ} {K : Set (ThomSpace θ n)} (hK : IsCompact K) :
    ∃ S : Finset (Σ m, cell (univ : Set X) m),
      IsClosedCells S ∧ K ⊆ part θ (cellUnion S) n := by
  classical
  let M : Set (Σ m, cell (univ : Set X) m) :=
    {e | ∃ p : Disc θ n, ‖p.1.2‖ < 1 ∧ ThomSpace.mk θ p ∈ K ∧ p.1.1 ∈ openCell e.1 e.2}
  choose pt hpt using fun e : M => e.2
  let px : M → X := fun e => (pt e).1.1
  have hinj : Function.Injective px := fun e f h => by
    by_contra hne
    exact (disjoint_openCell_of_ne (C := univ) (n := e.1.1) (i := e.1.2) (m := f.1.1) (j := f.1.2)
      fun h' => hne (Subtype.ext (by
        rcases e with ⟨⟨a, b⟩, _⟩; rcases f with ⟨⟨c, d⟩, _⟩; exact h'))).le_bot
      ⟨(hpt e).2.2, (show (pt e).1.1 = (pt f).1.1 from h) ▸ (hpt f).2.2⟩
  have hclosed : ∀ A : Set M, IsClosed (px '' A) := fun A => by
    rw [CWComplex.closed (univ : Set X) _ (subset_univ _)]
    intro m i
    obtain ⟨J, hJ, hiJ⟩ := exists_isClosedCells_closedCell (C := (univ : Set X)) m i
    refine (Set.Finite.subset ((J.finite_toSet.preimage Subtype.val_injective.injOn).image px)
      ?_).isClosed
    rintro _ ⟨⟨e, -, rfl⟩, hxi⟩
    exact ⟨e, mem_of_mem_openCell_of_mem_cellUnion (hpt e).2.2 (hiJ hxi), rfl⟩
  have key : ∀ (a b : Disc θ n ⊕ Unit), Relation.EqvGen (Rel θ n) a b → a = b ∨
      ((∀ p, a = .inl p → ‖p.1.2‖ = 1) ∧ ∀ p, b = .inl p → ‖p.1.2‖ = 1) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨p, rfl, rfl, hp⟩ := h
      exact Or.inr ⟨fun p' e => Sum.inl.inj e ▸ hp, fun _ e => nomatch e⟩
    | refl _ => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩
  -- every set of the chosen points of the Thom space is closed
  have hclosed' : ∀ A : Set M, IsClosed ((fun e => ThomSpace.mk θ (pt e)) '' A) := fun A => by
    refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
    have e₀ : Quot.mk (Rel θ n) ⁻¹' ((fun e => ThomSpace.mk θ (pt e)) '' A) =
        Sum.inl '' (pt '' A) := by
      ext a
      constructor
      · rintro ⟨e, he, h⟩
        rcases key _ _ (Quot.eqvGen_exact h) with h | ⟨h, -⟩
        · exact ⟨pt e, ⟨e, he, rfl⟩, h⟩
        · exact absurd (h _ rfl) (hpt e).1.ne
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
        exact ⟨e, he, rfl⟩
    refine (congrArg IsClosed e₀).mpr (IsClosedEmbedding.inl.isClosedMap _ ?_)
    -- the chosen vectors are a continuous function of their closed discrete set of points
    have hC : IsClosed (range px) := image_univ (f := px) ▸ hclosed univ
    have hd : DiscreteTopology (range px) := discreteTopology_iff_forall_isClosed.2 fun B =>
      isClosed_induced_iff.2 ⟨px '' {e | (⟨px e, e, rfl⟩ : range px) ∈ B}, hclosed _, by
        ext ⟨_, e, rfl⟩
        exact ⟨fun ⟨f, hf, hfe⟩ => hinj hfe ▸ hf, fun h => ⟨e, h, rfl⟩⟩⟩
    let v : range px → EuclideanSpace ℝ (Fin n) := fun x => (pt x.2.choose).1.2
    have hv : Continuous v := continuous_of_discreteTopology
    let F : Set (Disc θ n) := (fun p : Disc θ n => p.1.1) ⁻¹' (px '' A)
    have hF : IsClosed F := (hclosed A).preimage (continuous_fst.comp continuous_subtype_val)
    have e₁ : pt '' A = F ∩ {p | ∀ h : p.1.1 ∈ range px, p.1.2 = v ⟨p.1.1, h⟩} := by
      ext p
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨⟨e, he, rfl⟩, fun h => ?_⟩
        show _ = (pt h.choose).1.2
        rw [hinj h.choose_spec]
      · rintro ⟨⟨e, he, hpe⟩, h⟩
        refine ⟨e, he, Subtype.ext (Prod.ext hpe ?_)⟩
        rw [h ⟨e, hpe⟩]
        show _ = (pt _).1.2
        rw [hinj ((⟨e, hpe⟩ : p.1.1 ∈ range px).choose_spec.trans hpe.symm)]
    rw [e₁]
    let G : F → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun p =>
      (p.1.1.2, v ⟨p.1.1.1, image_subset_range px A p.2⟩)
    have hval : Continuous fun p : Disc θ n => p.1 := continuous_subtype_val
    have hi : Continuous fun p : F => (p : Disc θ n).1 := hval.comp continuous_subtype_val
    have hG : Continuous G := hi.snd.prodMk (hv.comp (hi.fst.subtype_mk _))
    have := (isClosed_eq (continuous_fst.comp hG) (continuous_snd.comp hG))
    convert hF.isClosedMap_subtype_val _ this using 1
    ext p
    exact ⟨fun ⟨hp, h⟩ => ⟨⟨p, hp⟩, h _, rfl⟩, fun ⟨⟨q, hq⟩, h, e⟩ => e ▸ ⟨hq, fun _ => h⟩⟩
  have hinj' : Function.Injective fun e => ThomSpace.mk θ (pt e) := fun e f h => by
    rcases key _ _ (Quot.eqvGen_exact h) with h | ⟨h, -⟩
    · exact hinj (congrArg (fun p => p.1.1) (Sum.inl.inj h))
    · exact absurd (h _ rfl) (hpt e).1.ne
  have hfin : M.Finite := by
    let f : M → ThomSpace θ n := fun e => ThomSpace.mk θ (pt e)
    have hd : DiscreteTopology (range f) := discreteTopology_iff_forall_isClosed.2 fun B =>
      isClosed_induced_iff.2 ⟨f '' {e | (⟨f e, e, rfl⟩ : range f) ∈ B}, hclosed' _, by
        ext ⟨_, e, rfl⟩
        exact ⟨fun ⟨g, hg, hge⟩ => hinj' hge ▸ hg, fun h => ⟨e, h, rfl⟩⟩⟩
    exact @Set.toFinite _ M (Set.finite_range_iff hinj' |>.1
      ((hK.of_isClosed_subset (image_univ (f := f) ▸ hclosed' univ)
        (range_subset_iff.2 fun e => (hpt e).2.1)).finite ⟨hd⟩))
  obtain ⟨S, hS, hMS⟩ := exists_isClosedCells_superset hfin.toFinset
  refine ⟨S, hS, Quot.ind fun a hz => ?_⟩
  rcases a with p | u
  · refine or_iff_not_imp_right.2 fun h => hMS ?_
    have hx : p.1.1 ∈ (univ : Set X) := trivial
    rw [← CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, i, hxi⟩ := hx
    exact mem_cellUnion.2 ⟨⟨m, i⟩,
      hfin.mem_toFinset.2 ⟨p, lt_of_le_of_ne p.2.2.2 h, hz, hxi⟩, hxi⟩
  · trivial

/-- The family is exhausted by the finite subcomplexes. -/
theorem iUnion_thomFamily_cellUnion :
    Local.Sub.iUnion (fun S : {S : Finset (Σ m, cell (univ : Set X) m) // IsClosedCells S} =>
      thomFamily θ j (cellUnion S.1)) = Local.Sub.full _ := by
  classical
  refine le_antisymm (fun _ _ _ _ => trivial) fun e l z _ => ?_
  obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop z
  let Y := spectrumShift (madsenTillmann θ) j
  let proj : Fin ((show ℕ from e.1) + 1) →
      C(((smashFiniteSet Y).obj e.1).space q, ThomSpace θ (j + q)) := fun i =>
    ⟨Quot.lift (fun p => if p.2 = i ∧ p.2 ≠ 0 then p.1 else ThomSpace.base θ _) (fun p p' h => by
        have key : ∀ r, Y.IsCollapsed _ {0} q r →
            (if r.2 = i ∧ r.2 ≠ 0 then r.1 else ThomSpace.base θ _) = ThomSpace.base θ _ :=
          fun r hr => by
            by_cases h' : r.2 = i ∧ r.2 ≠ 0
            · exact (if_pos h').trans (hr.resolve_right h'.2)
            · exact if_neg h'
        exact (key p h.1).trans (key p' h.2).symm),
      continuous_quot_lift _ (continuous_prod_of_discrete_right.2 fun k => by
        by_cases h : k = i ∧ k ≠ 0
        · exact (continuous_id (X := ThomSpace θ (j + q))).congr fun _ => (if_pos h).symm
        · exact (continuous_const (X := ThomSpace θ (j + q))
            (y := ThomSpace.base θ (j + q))).congr fun _ => (if_neg h).symm)⟩
  let val : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → unitInterval),
      ((smashFiniteSet Y).obj e.1).space q) :=
    ⟨fun p => loopValue x p.1 p.2, continuous_eval.comp (((continuous_subtype_val.comp
      ((loopStage ((smashFiniteSet Y).obj e.1) q).toSSetObjEquiv l x).continuous).comp
        continuous_fst).prodMk continuous_snd)⟩
  choose S hS hKS using fun i => exists_isClosedCells_subset_part θ
    ((isCompact_range val.continuous).image (proj i).continuous)
  obtain ⟨U, hU, hSU⟩ := exists_isClosedCells_superset (Finset.univ.biUnion S)
  refine ⟨⟨U, hU⟩, (mem_gammaPart_iff _).2 ⟨q, x, rfl, fun t v => ?_⟩⟩
  obtain ⟨⟨a, i⟩, ha⟩ := Quot.exists_rep (loopValue x t v)
  refine (congrArg (· ∈ _) ha).mp ?_
  refine (mk_mem_range_smashRestrict a i).2 (or_iff_not_imp_right.2 fun hi => ?_)
  have hmem : a ∈ part θ (cellUnion (S i)) (j + q) :=
    hKS i ⟨_, ⟨(t, v), rfl⟩, (congrArg (proj i) ha.symm).trans (if_pos ⟨rfl, hi⟩)⟩
  exact part_mono θ ((cellUnion_mono (Finset.subset_biUnion_of_mem S (Finset.mem_univ i))).trans
    hSU) _ hmem

end Exhaust

end CobordismProgram.Excision
