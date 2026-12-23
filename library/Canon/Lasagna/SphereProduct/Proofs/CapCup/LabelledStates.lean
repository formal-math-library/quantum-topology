/-
The Khovanov homology of drawn links and the maps of cobordisms, read on labelled states.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Shells
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordChains

/-!
# The homology of drawn links on labelled states

The labellings of the circles of formal sums of smoothings are the values of a functor, so the
bracket of a drawn link has a complex of labellings, whose homology is the Khovanov homology of the
link.  The map of a cobordism is that of its formal value on labellings, up to one sign.  When some
components are reversed, the classes of the cycles that live on the states with a given crossing
correspond.

## Main definitions and results

* `StatementNotions.LabelledStates.labelFunctor`, `StatementNotions.LabelledStates.homologyIso`;
* `StatementNotions.LabelledStates.exists_khMap_eq`: the map of a cobordism;
* `StatementNotions.LabelledStates.map_flipHomologyIso_classesOn`: reversed components.
-/

noncomputable section

open CategoryTheory BarNatan
open Canon.BarNatan (UndottedCob toKobUpToSign)
open Canon.LinkCobordism (drawnBracket)
open Canon.LinkHomology (KhovanovLabel)
open TopologicalFour.BallSurfaces (labelMap LabelFamily labels labels_map labels_bijective
  labelMap_id labelMap_comp labelMap_add labelMap_apply chainSum)
open HomologicalComplex (homologyMap)
open Lasagna Lasagna.DrawnRecord
open FurtherProofs.ExoticSurfaces (recordIso twistedIso_eq labelMap_recordIso)

namespace StatementNotions.LabelledStates

/-! ### Labellings as a functor -/

/-- The labellings of the circles of formal sums. -/
def labelFunctor : Mat_ (UndottedCob ℤ 0) ⥤ ModuleCat.{0} ℤ where
  obj M := ModuleCat.of ℤ (LabelFamily M)
  map x := ModuleCat.ofHom (labelMap x)
  map_id M := ModuleCat.hom_ext (labelMap_id M)
  map_comp x y := ModuleCat.hom_ext (labelMap_comp x y)

instance : labelFunctor.Additive where
  map_add {_ _ x y} := ModuleCat.hom_ext (labelMap_add x y)

/-- Khovanov's chains of a formal sum are its labellings. -/
def labelsEquiv (M : Mat_ (Cob3l 0)) :
    chainSum.obj M ≃ₗ[ℤ] LabelFamily (matToUndotted.obj M) :=
  LinearEquiv.ofBijective
    { labels M with
      map_smul' := fun n v => by simpa using map_intCast_smul (labels M) ℤ ℤ n v }
    (labels_bijective M)

/-- Khovanov's chains of formal sums are the labellings. -/
def labelsIso : chainSum ≅ matToUndotted ⋙ labelFunctor :=
  NatIso.ofComponents (fun M => (labelsEquiv M).toModuleIso)
    fun f => ModuleCat.hom_ext (LinearMap.ext fun v => (labels_map f v).symm)

/-- A matrix of formal cobordisms sends a family to zero in a place that no non-zero entry joins to
a non-zero member of the family. -/
theorem labelMap_eq_zero {M N : Mat_ (UndottedCob ℤ 0)} {x : M ⟶ N} {q : N.ι} {w : LabelFamily M}
    (h : ∀ p, x p q = 0 ∨ w p = 0) : labelMap x w q = 0 := by
  refine (labelMap_apply x w q).trans (Finset.sum_eq_zero fun p _ => ?_)
  rcases h p with h | h
  · rw [h]
    show Canon.BarNatan.dottedHomMap ℤ _ _ (Canon.BarNatan.localToDotted _ _ 0) _ = 0
    simp
  · rw [h, map_zero]

/-! ### The homology of a drawn link -/

variable (so : StateOrders)

/-- The formal Khovanov complex of a drawn link. -/
abbrev formalComplex (X : DrawnRecord) : Kom (Mat_ (Cob3l 0)) :=
  (toKob 0).obj (khovanovBracket X.diagram Fin.instLinearOrder (so X.diagram))

/-- The complex of labellings of a drawn link. -/
abbrev labelComplex (X : DrawnRecord) : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).obj (drawnBracket X.frame.drawnDiagram)

/-- Khovanov's complex of a drawn link is its complex of labellings. -/
def chainsIso (X : DrawnRecord) : tqftComplex (formalComplex so X) ≅ labelComplex X :=
  (NatIso.mapHomologicalComplex labelsIso (ComplexShape.up ℤ)).app (formalComplex so X).obj ≪≫
    (labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso (recordIso so X)

/-- The homology of a drawn link is that of its complex of labellings. -/
def homologyIso (X : DrawnRecord) (r : ℤ) :
    khTotal so X.diagram r ≅ (labelComplex X).homology r :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) r).mapIso
    (chainsIso so X)

variable {so} {X Y : DrawnRecord}

/-- A map of formal complexes on Khovanov's chains, read on labellings. -/
theorem map_comp_chainsIso (f : formalComplex so X ⟶ formalComplex so Y)
    (ψ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket Y.frame.drawnDiagram)
    (h : komToUndotted.map f ≫ (recordIso so Y).hom = (recordIso so X).hom ≫ ψ) :
    (chainSum.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom ≫ (chainsIso so Y).hom =
      (chainsIso so X).hom ≫ (labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ := by
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((NatIso.mapHomologicalComplex labelsIso (ComplexShape.up ℤ)).hom.naturality f.hom))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact ((labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _).symm.trans
    ((congrArg _ h).trans ((labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _))

/-- **The map of a cobordism is that of its formal value on labellings**, up to one sign. -/
theorem exists_khMap_eq {S : Knot.LinkCobordism X.link Y.link}
    {ψ : drawnBracket X.frame.drawnDiagram ⟶ drawnBracket Y.frame.drawnDiagram}
    (hψ : S.toSlab.IsFormalValue X.frame.toDrawing Y.frame.toDrawing
      ((toKobUpToSign ℤ).map ψ)) :
    ∃ σ : ℤˣ, ∀ r, khMap so X Y S r ≫ (homologyIso so Y r).hom =
      (σ : ℤ) • ((homologyIso so X r).hom ≫ homologyMap
        ((labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) r) := by
  obtain ⟨J, hm, -⟩ := (exists_movie S).choose_spec
  set m := (exists_movie S).choose
  obtain ⟨g, hg, he⟩ := (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).movie m
    X.frame J Y.frame S hm
  obtain rfl := Canon.LinkCobordism.IsFormalValue.eq hg hψ
  let e := recordIso so X
  let e' := recordIso so Y
  have he' : (toKobUpToSign ℤ).map (komToUndotted.map (m.map so)) =
      (toKobUpToSign ℤ).map (e.hom ≫ ψ ≫ e'.inv) := by
    rw [Functor.map_comp, Functor.map_comp]
    refine he.trans ?_
    rw [show (BarNatan.stepValues_of_readings (so := so) BarNatan.hasReadings).iso X.diagram
      X.frame = _ from twistedIso_eq so X, show (BarNatan.stepValues_of_readings (so := so)
        BarNatan.hasReadings).iso Y.diagram Y.frame = _ from twistedIso_eq so Y]
    rfl
  obtain ⟨σ, ⟨H⟩⟩ : ∃ σ : ℤˣ, Nonempty (Homotopy (komToUndotted.map (m.map so))
      ((σ : ℤ) • (e.hom ≫ ψ ≫ e'.inv))) := by
    rcases (BarNatan.toKobUpToSign_map_eq_iff _ _).1 he' with h | h
    · exact ⟨1, by simpa using h⟩
    · exact ⟨-1, by simpa using h⟩
  have H' : Homotopy (e.inv ≫ komToUndotted.map (m.map so) ≫ e'.hom) ((σ : ℤ) • ψ) :=
    ((H.compRight e'.hom).compLeft e.inv).trans (.ofEq (by simp))
  refine ⟨σ, fun r => ?_⟩
  have h₂ : homologyMap ((labelFunctor.mapHomologicalComplex
      (ComplexShape.up ℤ)).map (e.inv ≫ komToUndotted.map (m.map so) ≫ e'.hom)) r =
      (σ : ℤ) • homologyMap
        ((labelFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ) r := by
    rw [(labelFunctor.mapHomotopy H').homologyMap_eq r, Functor.map_zsmul]
    exact Functor.map_zsmul (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ) r)
  have h₁ : m.homologyMap khFunctor so r ≫ (homologyIso so Y r).hom = (homologyIso so X r).hom ≫
      homologyMap ((labelFunctor.mapHomologicalComplex
        (ComplexShape.up ℤ)).map (e.inv ≫ komToUndotted.map (m.map so) ≫ e'.hom)) r :=
    (HomologicalComplex.homologyMap_comp _ _ r).symm.trans
      ((congrArg (fun f => homologyMap f r) (map_comp_chainsIso (m.map so)
        (e.inv ≫ komToUndotted.map (m.map so) ≫ e'.hom) (by simp [e, e']))).trans
        (HomologicalComplex.homologyMap_comp _ _ r))
  exact h₁.trans (by rw [h₂, Preadditive.comp_zsmul])

/-! ### Chains on some of the states -/

/-- The chains of a formal sum without labellings in the places of `P`. -/
def chainsOff (M : Mat_ (Cob3l 0)) (P : Set M.ι) : Submodule ℤ (chainSum.obj M) :=
  (Submodule.pi (R := ℤ) (φ := fun p : M.ι =>
    (((matToUndotted.obj M).X p).smoothing.Circle → KhovanovLabel) → ℤ) P fun _ => ⊥).comap
      (labelsEquiv M).toLinearMap

/-- Isomorphisms whose entries join places of `P` to places of `Q` only keep such chains. -/
theorem mem_chainsOff_iff {M N : Mat_ (Cob3l 0)} (φ : M ≅ N) {P : Set M.ι} {Q : Set N.ι}
    (h : ∀ p, ∀ q ∈ Q, p ∈ P ∨ φ.hom p q = 0) (h' : ∀ p ∈ P, ∀ q, q ∈ Q ∨ φ.inv q p = 0)
    (x : chainSum.obj M) : x ∈ chainsOff M P ↔ (chainSum.map φ.hom).hom x ∈ chainsOff N Q := by
  have key : ∀ {M N : Mat_ (Cob3l 0)} (φ : M ⟶ N) {P : Set M.ι} {Q : Set N.ι},
      (∀ p, ∀ q ∈ Q, p ∈ P ∨ φ p q = 0) → ∀ x ∈ chainsOff M P,
        (chainSum.map φ).hom x ∈ chainsOff N Q := fun φ P Q h x hx q hq => by
    refine (congrFun (labels_map φ x) q).symm.trans (labelMap_eq_zero fun p => ?_)
    exact (h p q hq).elim (fun hp => .inr (hx p hp)) fun hp =>
      .inl ((congrArg toUndotted.map hp).trans (Functor.map_zero _ _ _))
  refine ⟨key φ.hom h x, fun hx => ?_⟩
  have e : (chainSum.map φ.inv).hom ((chainSum.map φ.hom).hom x) = x :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (chainSum.mapIso φ).hom_inv_id) x
  exact e ▸ key φ.inv (fun q p hp => h' p hp q) _ hx

/-- A map between equal complexes in one degree. -/
theorem eqToHom_comp_f {V : Type*} [Category V] [Preadditive V] {C D C' D' : CochainComplex V ℤ}
    (a : C = D) (b : C' = D') (R : D ⟶ C') (j : ℤ) :
    (eqToHom a ≫ R ≫ eqToHom b).f j = eqToHom (congrArg (fun K => K.X j) a) ≫ R.f j ≫
      eqToHom (congrArg (fun K => K.X j) b) := by
  subst a b
  simp

section flip

variable {X : OrientedTangleDiagram []} (f : X.Flip) {k : ℤ}

/-- The comparison of the bracket of a diagram with that of the diagram with reversed components is
diagonal. -/
theorem flipComplexIso_hom_f (so' : LinearOrder (X.flip f).State)
    (so : LinearOrder X.State) (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k) (j : ℤ) :
    (X.flipComplexIso f so' so h).hom.f j =
      cubeShiftSign k j • cubeMatrix (cubeDelta fun s => Cob3l.of (X.smoothing s)) so'
        (X.flip f).numNegative j so X.numNegative (j + k) := by
  have h₁ := toKob_obj_khovanovBracket_obj (X.flip f) inferInstance so'
  have h₀ := toKob_obj_khovanovBracket_obj X inferInstance so
  have e : (X.flipComplexIso f so' so h).hom = eqToHom h₁ ≫ (cubeComplexRegradeIso
        X.cubeEdgeMap (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).hom ≫
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀.symm) := by
      exact congrArg (fun z => eqToHom h₁ ≫ (cubeComplexRegradeIso X.cubeEdgeMap
        (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).hom ≫ z)
        (eqToHom_map (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k) h₀.symm)
  refine (congrArg (fun z => HomologicalComplex.Hom.f z j) e).trans ?_
  refine (eqToHom_comp_f h₁ _ _ j).trans ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact cubeComplexRegradeIso_hom_f _ _ _ _ _ h j

/-- So is its inverse. -/
theorem flipComplexIso_inv_f (so' : LinearOrder (X.flip f).State)
    (so : LinearOrder X.State) (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k) (j : ℤ) :
    (X.flipComplexIso f so' so h).inv.f j =
      cubeShiftSign k j • cubeMatrix (cubeDelta fun s => Cob3l.of (X.smoothing s)) so
        X.numNegative (j + k) so' (X.flip f).numNegative j := by
  have h₁ := toKob_obj_khovanovBracket_obj (X.flip f) inferInstance so'
  have h₀ := toKob_obj_khovanovBracket_obj X inferInstance so
  have e : (X.flipComplexIso f so' so h).inv =
        eqToHom (congrArg (fun K : CochainComplex (Mat_ (Cob3l 0)) ℤ => K⟦k⟧) h₀) ≫
        (cubeComplexRegradeIso X.cubeEdgeMap
          (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
          inferInstance so' so h).inv ≫ eqToHom h₁.symm := by
      exact (Category.assoc _ _ _).trans (congrArg (fun z => z ≫ (cubeComplexRegradeIso
        X.cubeEdgeMap (TangleDiagram.isCommCube_cubeEdgeMap_of_isDrawable X.toTangleDiagram).1
        inferInstance so' so h).inv ≫ eqToHom h₁.symm)
        (eqToHom_map (shiftFunctor (CochainComplex (Mat_ (Cob3l 0)) ℤ) k) h₀))
  refine (congrArg (fun z => HomologicalComplex.Hom.f z j) e).trans ?_
  refine (eqToHom_comp_f _ h₁.symm _ j).trans ?_
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact cubeComplexRegradeIso_inv_f _ _ _ _ _ h j

variable (X) in
/-- The places of the states without the crossing `c`. -/
def placesOff (so : LinearOrder X.State) (c : X.Crossing) (r : ℤ) :
    Set (((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)).obj.X r).ι :=
  {a : Fin (cubeLayer X.Crossing X.numNegative r).card | cubeVertex so X.numNegative r a c = false}

variable (X) in
/-- The classes of the cycles that live on the states with the crossing `c`. -/
def classesOn (so : LinearOrder X.State) (c : X.Crossing) (r : ℤ) :
    Submodule ℤ ((homology khFunctor r).obj
      ⟨(toKob 0).obj (khovanovBracket X Fin.instLinearOrder so)⟩) :=
  ((chainsOff _ (placesOff X so c r)).comap
    ((tqftComplex ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so))).iCycles r).hom).map
    ((tqftComplex ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder so))).homologyπ r).hom

/-- **Reversed components keep the classes on the states with a crossing.** -/
theorem map_flipHomologyIso_classesOn (so' : LinearOrder (X.flip f).State)
    (so : LinearOrder X.State) (h : ((X.flip f).numNegative : ℤ) = X.numNegative + k)
    (r r' : ℤ) (hr : k + r = r') (c : X.Crossing) :
    (classesOn (X.flip f) so' c r).map
        (OrientedTangleDiagram.flipHomologyIso f khFunctor so' so h r r' hr).hom.hom =
      classesOn X so c r' := by
  let G := chainSum.mapHomologicalComplex (ComplexShape.up ℤ)
  refine map_homologyπ_shift_eq
    (G.mapIso (X.flipComplexIso f so' so h) ≪≫ (G.commShiftIso k).app _) r r' hr _ _ fun x => ?_
  obtain rfl : r' = r + k := by omega
  refine mem_chainsOff_iff ((HomologicalComplex.eval (Mat_ (Cob3l 0)) (ComplexShape.up ℤ) r).mapIso
      (X.flipComplexIso f so' so h)) (P := placesOff (X.flip f) so' c r)
      (Q := placesOff X so c (r + k)) ?_ ?_ x
  · intro p q hq
    by_cases e : cubeVertex so' (X.flip f).numNegative r p = cubeVertex so X.numNegative (r + k) q
    · exact .inl ((congrFun e c).trans hq)
    · refine .inr ((congrFun (congrFun (flipComplexIso_hom_f f so' so h r) p) q).trans ?_)
      exact (congrArg (cubeShiftSign k r • ·)
        (cubeDelta_of_ne (fun s => Cob3l.of (X.smoothing s)) e)).trans (zsmul_zero _)
  · intro p hp q
    by_cases e : cubeVertex so X.numNegative (r + k) q = cubeVertex so' (X.flip f).numNegative r p
    · exact .inl ((congrFun e c).trans hp)
    · refine .inr ((congrFun (congrFun (flipComplexIso_inv_f f so' so h r) q) p).trans ?_)
      exact (congrArg (cubeShiftSign k r • ·)
        (cubeDelta_of_ne (fun s => Cob3l.of (X.smoothing s)) e)).trans (zsmul_zero _)

end flip

section drawn

/-- The layer of the drawn code of one degree. -/
abbrev DrawnLayer (X : OrientedTangleDiagram []) (r : ℤ) : Type :=
  (Canon.VirtualTangleDiagram.ofLinkDiagram (X.toCode.1.toLinkDiagram X.toCode.2)).Layer r

/-- The chains on the states with the crossing `c`, read on the drawn code. -/
theorem mem_chainsOff_placesOff_iff (X : DrawnRecord) (so : StateOrders) (c : X.diagram.Crossing)
    (r : ℤ) (x : (tqftComplex (formalComplex so X)).X r) :
    x ∈ chainsOff _ (placesOff X.diagram (so X.diagram) c r) ↔
      ∀ B : DrawnLayer X.diagram r, c ∉ B.1 →
        labelMap ((recordIso so X).hom.f r) (labels _ x) B = 0 := by
  have key : ∀ a, labelMap ((recordIso so X).hom.f r) (labels _ x)
      (X.diagram.columnEquiv (so X.diagram) r a) = 0 ↔ labels _ x a = 0 := fun a => by
    let e := X.diagram.loopCircleEquiv X.frame.toDrawing.isPlanar_ofLinkDiagram
      (cubeVertex (so X.diagram) X.diagram.numNegative r a)
    refine ⟨fun h => funext fun y => ?_, fun h => funext fun y => ?_⟩
    · refine Eq.trans ?_ ((labelMap_recordIso r (labels _ x) a (y ∘ e.symm)).symm.trans
        (congrFun h _))
      exact congrArg (labels _ x a) (funext fun C => congrArg y (e.symm_apply_apply C).symm)
    · exact (labelMap_recordIso r (labels _ x) a y).trans (congrFun h _)
  have hmem : ∀ a, c ∈ (X.diagram.columnEquiv (so X.diagram) r a).1 ↔
      cubeVertex (so X.diagram) X.diagram.numNegative r a c = true :=
    fun a => X.diagram.mem_stateSet
  constructor
  · intro h B hB
    obtain ⟨a, rfl⟩ := (X.diagram.columnEquiv (so X.diagram) r).surjective B
    exact (key a).2 (h a (Bool.eq_false_of_not_eq_true fun h' => hB ((hmem a).2 h')))
  · intro h a ha
    exact (key a).1 (h _ fun hc => Bool.false_ne_true (ha.symm.trans ((hmem a).1 hc)))

end drawn

end StatementNotions.LabelledStates
