import Canon.HigherFusion.Condensation.Proofs.Fibration.RelativeMapping
import Canon.HigherFusion.Condensation.Proofs.InjectiveCells.Filtration

/-!
# Injective fibrations are detected on cells

On multi-indices a cellwise fibration whose target has Kan levels is an injective fibration: a
lifting problem against a monomorphism which is a levelwise weak equivalence is solved along the
filtration by degree. The members of the filtration are levelwise weakly equivalent to the
source, as the same argument applied to right Kan extensions of fibrations shows.

## Main results

* `HigherFusion.Condensation.IsCellwiseFibration.isInjectiveFibration`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ}

section Ran

variable (j : (MultiSimplex n)ᵒᵖ) {E₀ B₀ : SSet.{u}}

/-- The right Kan extension of a fibration from an index is a cellwise fibration. -/
theorem isCellwiseFibration_evaluationRightAdjoint (π : E₀ ⟶ B₀) [Fibration π] :
    IsCellwiseFibration ((evaluationRightAdjoint SSet.{u} j).map π) := by
  have h : ∀ {X Y : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (g : X ⟶ Y),
      SSet.anodyneExtensions (g.app j) →
        HasLiftingProperty g ((evaluationRightAdjoint SSet.{u} j).map π) := fun g hg =>
    ((evaluationAdjunctionLeft SSet.{u} j).hasLiftingProperty_iff g π).1
      (hg _ ((SSet.modelCategoryQuillen.fibration_iff π).1 inferInstance))
  exact ⟨fun c m k => h _ (mapSpace.anodyneExtensions_box_app _ (horn_ι_mem_J _ _) j),
    fun c m k => h _ ((SSet.anodyneExtensions.horn_ι k).whiskerLeft _)⟩

/-- The right Kan extension of a Kan complex from an index has Kan levels. -/
theorem kanComplex_evaluationRightAdjoint_obj [SSet.KanComplex B₀] (k : (MultiSimplex n)ᵒᵖ) :
    SSet.KanComplex (((evaluationRightAdjoint SSet.{u} j).obj B₀).obj k) := by
  rw [SSet.KanComplex.iff]
  intro m i f hf
  let R := (evaluationRightAdjoint SSet.{u} j).obj B₀
  let adj := evaluationAdjunctionLeft SSet.{u} j
  let g := Functor.whiskerLeft (mapSpace.uliftCorep.{u} k)
    ((tensoringRight SSet.{u}).map Λ[m + 1, i].ι)
  have ha := (SSet.anodyneExtensions.horn_ι.{u} i).whiskerLeft ((mapSpace.uliftCorep.{u} k).obj j)
  have : Mono (g.app j) := Canon.mono_of_anodyneExtensions ha
  obtain ⟨v, hv⟩ := exists_extension_of_isWeakEquivalence (g.app j) (.of_anodyne ha)
    ((adj.homEquiv _ _).symm (mapSpace.homEquiv (hf.desc ≫ (mapSpace.evalUliftCorep k R).inv)))
  have hv' : g ≫ adj.homEquiv _ _ v =
      mapSpace.homEquiv (hf.desc ≫ (mapSpace.evalUliftCorep k R).inv) := by
    apply (adj.homEquiv _ _).symm.injective
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact hv
  refine ⟨mapSpace.homEquiv.symm (adj.homEquiv _ _ v) ≫ (mapSpace.evalUliftCorep k R).hom,
    fun l hl => ?_⟩
  have e : Λ[m + 1, i].ι ≫ mapSpace.homEquiv.symm (adj.homEquiv _ _ v) =
      hf.desc ≫ (mapSpace.evalUliftCorep k R).inv :=
    mapSpace.homEquiv.injective (by
      rw [mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
      exact hv')
  rw [← SSet.horn.ι_ι i l hl, Category.assoc, reassoc_of% e, Iso.inv_hom_id, Category.comp_id]
  simp

end Ran

section Evaluation

variable {Z : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j k : (MultiSimplex n)ᵒᵖ} {K : SSet.{u}}

/-- The map out of a corepresented diagram times a space, from its value at the identity. -/
theorem homEquiv_uliftCorep_apply (ψ : K ⟶ mapSpace (mapSpace.uliftCorep.{u} j) Z) (g : j ⟶ k)
    (l : SimplexCategoryᵒᵖ) (w : K.obj l) :
    ((mapSpace.homEquiv ψ).app k).app l (⟨g⟩, w) =
      (Z.map g).app l ((mapSpace.evalUliftCorep j Z).hom.app l (ψ.app l w)) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((mapSpace.homEquiv ψ).naturality g) l) ((⟨𝟙 j⟩, w) :
      ((mapSpace.uliftCorep.{u} j).obj j).obj l × _))
  exact congrArg (fun t => ((mapSpace.homEquiv ψ).app k).app l (t, w))
    (ULift.ext _ _ (Category.id_comp g).symm)

/-- The map out of a corepresented diagram given by a map into a level. -/
theorem homEquiv_evalUliftCorep_inv_apply (χ : K ⟶ Z.obj j) (g : j ⟶ k)
    (l : SimplexCategoryᵒᵖ) (w : K.obj l) :
    ((mapSpace.homEquiv (χ ≫ (mapSpace.evalUliftCorep j Z).inv)).app k).app l (⟨g⟩, w) =
      (Z.map g).app l (χ.app l w) :=
  (homEquiv_uliftCorep_apply _ g l w).trans (congrArg ((Z.map g).app l)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (((Category.assoc _ _ _).trans
      (congrArg (χ ≫ ·) (mapSpace.evalUliftCorep j Z).inv_hom_id)).trans (Category.comp_id χ)) l)
        w))

end Evaluation

namespace IsCellwiseFibration

variable {X Y : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y}

/-- Composition with a cellwise fibration over Kan levels gives Kan complexes of maps out of a
corepresented diagram, and restriction to its boundary is a fibration between Kan complexes. -/
theorem fibration_relativeRestriction_cellBoundaryι (hp : IsCellwiseFibration p)
    (hY : ∀ j, SSet.KanComplex (Y.obj j)) (c : MultiSimplex n) :
    SSet.KanComplex (mapSpace (mapSpace.uliftCorep.{u} (op c)) X) ∧
      SSet.KanComplex (pullback (mapSpace.precomp (cellBoundaryι.{u} c) Y)
        (mapSpace.postcomp (cellBoundary.{u} c) p)) ∧
      Fibration (relativeRestriction p (cellBoundaryι.{u} c)) := by
  have := hY (op c)
  have := hp.fibration_postcomp c
  have hM : SSet.KanComplex (mapSpace (mapSpace.uliftCorep.{u} (op c)) Y) :=
    isFibrant_of_fibration (mapSpace.evalUliftCorep (op c) Y).hom
  have := fibration_pullback_fst (mapSpace.precomp (cellBoundaryι.{u} c) Y)
    (mapSpace.postcomp (cellBoundary.{u} c) p)
  have hT : SSet.KanComplex (pullback (mapSpace.precomp (cellBoundaryι.{u} c) Y)
      (mapSpace.postcomp (cellBoundary.{u} c) p)) := isFibrant_of_fibration (pullback.fst _ _)
  have hR : Fibration (relativeRestriction p (cellBoundaryι.{u} c)) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro K L i hi
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
    obtain ⟨m, ⟨k⟩⟩ := hi
    exact hasLiftingProperty_relativeRestriction_of_box p _ _ (hp.box c m k)
  exact ⟨isFibrant_of_fibration (relativeRestriction p (cellBoundaryι.{u} c)), hT, hR⟩

variable {A M : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (i : A ⟶ M) [Mono i]

omit [Mono i] in
/-- A lift over a member of the filtration gives maps out of the boundary at a level of its
degree. -/
def boundaryMap {d : ℕ} {c : MultiSimplex n} (hc : degree c = d) (φ : cellsBelow i d ⟶ X) :
    cellBoundary.{u} c ⋙ tensorRight (M.obj (op c)) ⟶ X where
  app j :=
    { app := fun l => ↾fun z => (φ.app j).app l ⟨(M.map z.1.1.down).app l z.2,
        map_mem_of_factorsBelow (d := d) (g := z.1.1.down.unop) (hc ▸ z.1.2) z.2⟩
      naturality := fun l l' θ => by
        ext ⟨z, w⟩
        refine Eq.trans ?_ (NatTrans.naturality_apply (φ.app j) θ _)
        exact congrArg ((φ.app j).app l')
          (Subtype.ext (NatTrans.naturality_apply (M.map z.1.down) θ w)) }
  naturality j j' h := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun ⟨z, w⟩ => by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality h) l) _)
    exact congrArg ((φ.app j').app l) (Subtype.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (M.map_comp z.1.down h) l) w))

omit [Mono i] in
/-- The boundary maps of a lift lie over the levels of the next member. -/
theorem precomp_cellBoundaryι_eq {d : ℕ} {c : MultiSimplex n} (hc : degree c = d)
    (φ : cellsBelow i d ⟶ X) (v : cellsBelow i (d + 1) ⟶ Y)
    (hφp : φ ≫ p = cellsBelowLE (Nat.le_succ d) ≫ v)
    (vW : M.obj (op c) ⟶ Y.obj (op c))
    (hvW : ∀ l w, vW.app l w = (v.app (op c)).app l
      ⟨w, cellsBelowAt_mono (by rw [← hc]) l (mem_cellsBelowAt_self w)⟩) :
    (vW ≫ (mapSpace.evalUliftCorep (op c) Y).inv) ≫ mapSpace.precomp (cellBoundaryι.{u} c) Y =
      mapSpace.homEquiv.symm (boundaryMap i hc φ) ≫
        mapSpace.postcomp (cellBoundary.{u} c) p := by
  refine mapSpace.homEquiv.injective ?_
  rw [mapSpace.homEquiv_precomp]
  change _ = mapSpace.homEquiv (mapSpace.homEquiv.symm (boundaryMap i hc φ)) ≫ p
  rw [Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun j => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun ⟨z, w⟩ => ?_)
  refine (homEquiv_evalUliftCorep_inv_apply vW z.1.down l w).trans ?_
  refine (congrArg ((Y.map z.1.down).app l) (hvW l w)).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app hφp j) l)
    ⟨(M.map z.1.down).app l w, map_mem_of_factorsBelow (g := z.1.down.unop) (hc ▸ z.2) w⟩).symm
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality z.1.down) l) _).symm

omit [Mono i] in
/-- The boundary maps of a lift restrict to the lift on the member. -/
theorem precomp_cellBoundaryι_self {d : ℕ} {c : MultiSimplex n} (hc : degree c = d)
    (φ : cellsBelow i d ⟶ X) (φc : (cellsBelowAt i d (op c) : SSet.{u}) ⟶ X.obj (op c))
    (hφc : ∀ l w, φc.app l w = (φ.app (op c)).app l w) :
    (φc ≫ (mapSpace.evalUliftCorep (op c) X).inv) ≫ mapSpace.precomp (cellBoundaryι.{u} c) X =
      (cellsBelowAt i d (op c)).ι ≫ mapSpace.homEquiv.symm (boundaryMap i hc φ) := by
  refine mapSpace.homEquiv.injective ?_
  rw [mapSpace.homEquiv_precomp]
  refine Eq.trans ?_ (mapSpace.homEquiv_comp _ _).symm
  rw [Equiv.apply_symm_apply]
  refine NatTrans.ext (funext fun j => SSet.hom_ext fun l =>
    ConcreteCategory.hom_ext _ _ fun ⟨z, w⟩ => ?_)
  refine (homEquiv_evalUliftCorep_inv_apply φc z.1.down l w).trans ?_
  rw [hφc]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality z.1.down) l) w).symm

omit [Mono i] in
/-- A lift over a member of the filtration extends to a level of its degree, compatibly with the
boundary, when the member is weakly equivalent to that level. -/
theorem exists_lift_level (hp : IsCellwiseFibration p) (hY : ∀ j, SSet.KanComplex (Y.obj j))
    {d : ℕ} (φ : cellsBelow i d ⟶ X) (v : cellsBelow i (d + 1) ⟶ Y)
    (hφp : φ ≫ p = cellsBelowLE (Nat.le_succ d) ≫ v) (c : MultiSimplex n) (hc : degree c = d)
    (hweq : IsWeakEquivalence (cellsBelowAt i d (op c)).ι) :
    ∃ m : M.obj (op c) ⟶ X.obj (op c), (cellsBelowAt i d (op c)).ι ≫ m = φ.app (op c) ∧
      (∀ l w, (p.app (op c)).app l (m.app l w) = (v.app (op c)).app l
        ⟨w, cellsBelowAt_mono (by rw [← hc]) l (mem_cellsBelowAt_self w)⟩) ∧
      ∀ (c' : MultiSimplex n) (g : c' ⟶ c) (hg : FactorsBelow d g) l
        (w : (M.obj (op c)).obj l), (X.map g.op).app l (m.app l w) =
          (φ.app (op c')).app l ⟨(M.map g.op).app l w, map_mem_of_factorsBelow hg w⟩ := by
  obtain ⟨kX, kT, hR⟩ := hp.fibration_relativeRestriction_cellBoundaryι hY c
  let vW : M.obj (op c) ⟶ Y.obj (op c) :=
    SSet.Subcomplex.lift (B := cellsBelowAt i (d + 1) (op c)) (𝟙 _) (by
      rintro l w ⟨w', rfl⟩
      exact cellsBelowAt_mono (by rw [← hc]) l (mem_cellsBelowAt_self w')) ≫ v.app (op c)
  have wb := precomp_cellBoundaryι_eq i hc φ v hφp vW fun _ _ => rfl
  let φc : (cellsBelowAt i d (op c) : SSet.{u}) ⟶ X.obj (op c) := φ.app (op c)
  have hφc : φc ≫ p.app (op c) = (cellsBelowAt i d (op c)).ι ≫ vW :=
    NatTrans.congr_app hφp (op c)
  obtain ⟨L, hL, hL'⟩ := exists_lift_of_isWeakEquivalence
    (relativeRestriction p (cellBoundaryι.{u} c)) (cellsBelowAt i d (op c)).ι hweq
    (φc ≫ (mapSpace.evalUliftCorep (op c) X).inv)
    (pullback.lift _ _ wb) (by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, relativeRestriction_fst, pullback.lift_fst]
        refine (cancel_mono (mapSpace.evalUliftCorep (op c) Y).hom).1 ?_
        simp only [Category.assoc, mapSpace.postcomp_evalUliftCorep, Iso.inv_hom_id,
          Iso.inv_hom_id_assoc, Category.comp_id]
        exact hφc
      · simp only [Category.assoc, relativeRestriction_snd, pullback.lift_snd]
        rw [← Category.assoc]
        exact precomp_cellBoundaryι_self i hc φ φc fun _ _ => rfl)
  refine ⟨L ≫ (mapSpace.evalUliftCorep (op c) X).hom, ?_, fun l w => ?_, fun c' g hg l w => ?_⟩
  · rw [← Category.assoc, hL, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have e : (L ≫ (mapSpace.evalUliftCorep (op c) X).hom) ≫ p.app (op c) = vW := by
      rw [Category.assoc, ← mapSpace.postcomp_evalUliftCorep,
        ← relativeRestriction_fst p (cellBoundaryι.{u} c), Category.assoc, reassoc_of% hL',
        pullback.lift_fst_assoc]
      simp
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e l) w
  · have e : L ≫ mapSpace.precomp (cellBoundaryι.{u} c) X =
        mapSpace.homEquiv.symm (boundaryMap i hc φ) := by
      rw [← relativeRestriction_snd p (cellBoundaryι.{u} c), reassoc_of% hL', pullback.lift_snd]
    have e' := (congrArg mapSpace.homEquiv e).trans (Equiv.apply_symm_apply _ _)
    rw [mapSpace.homEquiv_precomp] at e'
    refine (homEquiv_uliftCorep_apply L g.op l w).symm.trans ?_
    let z : (cellBoundary.{u} c ⋙ tensorRight (M.obj (op c))).obj (op c') |>.obj l :=
      (⟨⟨g.op⟩, show FactorsBelow (degree c) g by rw [hc]; exact hg⟩, w)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e' (op c')) l) z

omit [Mono i] in
/-- A lift over a member of the filtration continues to the next when the member is weakly
equivalent to the levels. -/
theorem exists_lift_step (hp : IsCellwiseFibration p) (hY : ∀ j, SSet.KanComplex (Y.obj j))
    {d : ℕ} (hweq : ∀ c, IsWeakEquivalence (cellsBelowAt i d (op c)).ι)
    (φ : cellsBelow i d ⟶ X) (v : cellsBelow i (d + 1) ⟶ Y)
    (hφp : φ ≫ p = cellsBelowLE (Nat.le_succ d) ≫ v) :
    ∃ ψ : cellsBelow i (d + 1) ⟶ X, cellsBelowLE (Nat.le_succ d) ≫ ψ = φ ∧ ψ ≫ p = v := by
  choose m hm hmp hmb using fun c hc => exists_lift_level i hp hY φ v hφp c hc (hweq c)
  obtain ⟨ψ, hψ, hψm⟩ := exists_extend_cellsBelow φ m hm hmb
  refine ⟨ψ, hψ, ?_⟩
  ext j l x
  rcases exists_rep x.2 with h | ⟨c, g, y, hc, hx⟩
  · refine (congrArg ((p.app j).app l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app hψ j) l) ⟨x.1, h⟩)).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hφp j) l) ⟨x.1, h⟩
  · obtain rfl : x = ((cellsBelow i (d + 1)).map g.op).app l
        ⟨y, cellsBelowAt_mono (by rw [← hc]) l (mem_cellsBelowAt_self y)⟩ :=
      Subtype.ext hx.symm
    refine (congrArg ((p.app j).app l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ψ.naturality g.op) l) _)).trans ?_
    refine (congrArg (fun t => (p.app j).app l ((X.map g.op).app l t)) (hψm c hc l y)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality g.op) l) _).trans ?_
    refine (congrArg ((Y.map g.op).app l) (hmp c hc l y)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (v.naturality g.op) l) _).symm

/-- A member of the filtration over which all lifting problems are solved is weakly equivalent to
the levels. -/
theorem isWeakEquivalence_of_lifts (hi : IsLevelwiseWeakEquivalence i) (d : ℕ)
    (c : MultiSimplex n)
    (h : ∀ {X Y : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y}, IsCellwiseFibration p →
      (∀ j, SSet.KanComplex (Y.obj j)) → ∀ (f : A ⟶ X) (v : cellsBelow i d ⟶ Y),
      f ≫ p = toCellsBelow i d ≫ v →
        ∃ φ : cellsBelow i d ⟶ X, toCellsBelow i d ≫ φ = f ∧ φ ≫ p = v) :
    IsWeakEquivalence (cellsBelowAt i d (op c)).ι := by
  have hA : IsWeakEquivalence ((toCellsBelow i d).app (op c)) := by
    have : Mono ((toCellsBelow i d).app (op c) :
        A.obj (op c) ⟶ (cellsBelowAt i d (op c) : SSet.{u})) :=
      mono_of_mono_fac (show _ ≫ (cellsBelowAt i d (op c)).ι = i.app (op c) from rfl)
    refine .of_exists_lift _ fun E₀ B₀ _ _ π _ f₀ g₀ h₀ => ?_
    let adj := evaluationAdjunctionLeft SSet.{u} (op c)
    obtain ⟨l, hl, hl'⟩ := h
      (isCellwiseFibration_evaluationRightAdjoint (op c) π)
      (kanComplex_evaluationRightAdjoint_obj (op c)) (adj.homEquiv A E₀ f₀)
      (adj.homEquiv (cellsBelow i d) B₀ g₀)
      (by rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left, h₀]; rfl)
    refine ⟨(adj.homEquiv _ _).symm l, ?_, ?_⟩
    · exact (adj.homEquiv_naturality_left_symm _ _).symm.trans
        ((congrArg _ hl).trans (Equiv.symm_apply_apply _ _))
    · exact (adj.homEquiv_naturality_right_symm _ _).symm.trans
        ((congrArg _ hl').trans (Equiv.symm_apply_apply _ _))
  exact (IsWeakEquivalence.comp_iff_right hA).1 (hi (op c))

/-- Maps out of the source of a trivial cofibration lift over each member of the filtration, and
each member is weakly equivalent to the levels. -/
theorem exists_lift_cellsBelow (hi : IsLevelwiseWeakEquivalence i) :
    ∀ (d : ℕ) {X Y : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {p : X ⟶ Y}, IsCellwiseFibration p →
      (∀ j, SSet.KanComplex (Y.obj j)) → ∀ (f : A ⟶ X) (v : cellsBelow i d ⟶ Y),
      f ≫ p = toCellsBelow i d ≫ v →
        ∃ φ : cellsBelow i d ⟶ X, toCellsBelow i d ≫ φ = f ∧ φ ≫ p = v
  | 0, _, _, _, _, _, f, v, w => by
    have := isIso_toCellsBelow_zero (i := i)
    exact ⟨inv (toCellsBelow i 0) ≫ f, IsIso.hom_inv_id_assoc _ _,
      by rw [Category.assoc, w, IsIso.inv_hom_id_assoc]⟩
  | d + 1, X, Y, p, hp, hY, f, v, w => by
    obtain ⟨φ, hφ, hφp⟩ := exists_lift_cellsBelow hi d hp hY f
      (cellsBelowLE (Nat.le_succ d) ≫ v) (by rw [← Category.assoc, toCellsBelow_le, w])
    have hweq : ∀ c, IsWeakEquivalence (cellsBelowAt i d (op c)).ι := fun c =>
      isWeakEquivalence_of_lifts i hi d c (exists_lift_cellsBelow hi d)
    obtain ⟨ψ, hψ, hψp⟩ := exists_lift_step i hp hY hweq φ v hφp
    exact ⟨ψ, by rw [← toCellsBelow_le (i := i) (Nat.le_succ d), Category.assoc, hψ, hφ], hψp⟩

/-- Every member of the filtration of a trivial cofibration is weakly equivalent to the levels. -/
theorem isWeakEquivalence_cellsBelowAt (hi : IsLevelwiseWeakEquivalence i) (d : ℕ)
    (c : MultiSimplex n) : IsWeakEquivalence (cellsBelowAt i d (op c)).ι :=
  isWeakEquivalence_of_lifts i hi d c (exists_lift_cellsBelow i hi d)

variable {i}

/-- **Injective fibrations are detected on cells.** A cellwise fibration over a diagram with Kan
levels is an injective fibration. -/
theorem isInjectiveFibration (hp : IsCellwiseFibration p) (hY : ∀ j, SSet.KanComplex (Y.obj j)) :
    IsInjectiveFibration p := fun A M i _ hi => by
  refine ⟨fun {f v} sq => ?_⟩
  have hweq : ∀ (d : ℕ) c, IsWeakEquivalence (cellsBelowAt i d (op c)).ι := fun d =>
    isWeakEquivalence_cellsBelowAt i hi d
  let S := fun d => {φ : cellsBelow i d ⟶ X //
    toCellsBelow i d ≫ φ = f ∧ φ ≫ p = cellsBelowι i d ≫ v}
  have hzero : Nonempty (S 0) :=
    let ⟨φ, h₁, h₂⟩ := exists_lift_cellsBelow i hi 0 hp hY f (cellsBelowι i 0 ≫ v)
      (by rw [← Category.assoc, toCellsBelow_ι, sq.w])
    ⟨φ, h₁, h₂⟩
  have hstep : ∀ (d : ℕ) (φ : S d), ∃ ψ : S (d + 1),
      cellsBelowLE (Nat.le_succ d) ≫ ψ.1 = φ.1 := fun d φ => by
    obtain ⟨ψ, h₁, h₂⟩ := exists_lift_step i hp hY (hweq d) φ.1 (cellsBelowι i (d + 1) ≫ v)
      (by rw [φ.2.2, ← Category.assoc, cellsBelowLE_ι])
    exact ⟨⟨ψ, by rw [← toCellsBelow_le (i := i) (Nat.le_succ d), Category.assoc, h₁, φ.2.1],
      h₂⟩, h₁⟩
  choose next hnext using hstep
  let φ : ∀ d, S d := fun d => Nat.rec hzero.some next d
  have hφ : ∀ a b (h : a ≤ b), cellsBelowLE h ≫ (φ b).1 = (φ a).1 := by
    intro a b h
    induction h with
    | refl => rw [cellsBelowLE_refl, Category.id_comp]
    | @step m hm ih => rw [← cellsBelowLE_comp hm (Nat.le_succ m), Category.assoc,
        show (φ (m + 1)).1 = (next m (φ m)).1 from rfl, hnext, ih]
  let val : ∀ (j : (MultiSimplex n)ᵒᵖ) l, (M.obj j).obj l → (X.obj j).obj l := fun j l x =>
    (((φ (degree j.unop + 1)).1).app j).app l ⟨x, mem_cellsBelowAt_self x⟩
  have hval : ∀ d (j : (MultiSimplex n)ᵒᵖ) l x (h : x ∈ (cellsBelowAt i d j).obj l),
      val j l x = (((φ d).1).app j).app l ⟨x, h⟩ := fun d j l x h =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (hφ _ _ (le_max_left (degree j.unop + 1) d)) j) l) ⟨x, mem_cellsBelowAt_self x⟩).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (hφ _ _ (le_max_right (degree j.unop + 1) d)) j) l) ⟨x, h⟩)
  let L : M ⟶ X :=
    { app := fun j =>
        { app := fun l => ↾fun x => val j l x
          naturality := fun l l' θ => by
            ext x
            exact NatTrans.naturality_apply (((φ (degree j.unop + 1)).1).app j) θ
              ⟨x, mem_cellsBelowAt_self x⟩ }
      naturality := fun j j' g => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun x => by
        refine (hval _ j' l _ (map_mem_cellsBelowAt g (mem_cellsBelowAt_self x))).trans ?_
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (((φ (degree j.unop + 1)).1).naturality g) l)
          ⟨x, mem_cellsBelowAt_self x⟩ }
  refine CommSq.HasLift.mk' ⟨L, ?_, ?_⟩
  · ext j l a
    refine (hval 0 j l _ (.inl ⟨a, rfl⟩)).trans ?_
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (φ 0).2.1 j) l) a
  · ext j l x
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (φ (degree j.unop + 1)).2.2 j) l)
      ⟨x, mem_cellsBelowAt_self x⟩

end IsCellwiseFibration

end HigherFusion.Condensation
