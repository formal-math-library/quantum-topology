import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.SupportedFibres
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FibrewiseStable
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellExtensionSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.CellQuotientSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.ConeSupport
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.ModuleInputs
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedFibre
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.SupportConditions.CofibreClosed
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeQuotient
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# The supported modules orthogonal to an object of a fibre

Let `q` be a fibrewise Ind-completion of the supported coherent modules over the affines smooth
over a prestack and `x` an object of its fibre at one of them.  The supported modules none of
whose shifts maps nontrivially to `x` are closed under cofibres and retracts, and if every
supported module is one of them then `x` is zero.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main definitions and results

* `DerivedGeometry.Prestack.IsOrthogonalModule`: the class;
* `DerivedGeometry.Prestack.isCofibreClosed_isOrthogonalModule`,
  `DerivedGeometry.Prestack.IsOrthogonalModule.of_retract`: its closure;
* `DerivedGeometry.Prestack.isZeroVertex_of_forall_isOrthogonalModule`: detection.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated MonoidalCategory SSet InfinityCat
  InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

open DGModule (homClass homCycleOfHom homComp homId)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
  (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
  (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)

/-- The values of the completion at the supported modules over one point. -/
def pointValues : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) ⟶
    (InfinityCat.fibre q y : SSet.{u + 1}) :=
  supportedFibreMap Y N y ≫ fibreMap i hi.2.2.2.1.choose y

/-- Only zero maps go to `x` from the value of the object `v`, which is supported. -/
def IsOrthogonalObject (x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌)
    (v : (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))) _⦋0⦌) : Prop :=
  ∃ a : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌,
    a.1 = v ∧ Subsingleton (hoObj ((pointValues hi y).app _ a) ⟶ hoObj x)

/-- No shift of the module maps nontrivially to `x`. -/
def IsOrthogonalModule (x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj) : Prop :=
  ∀ n : ℤ, IsOrthogonalObject hi y x (moduleObject _ (M.shift n))

variable {hi y} {x : (InfinityCat.fibre q y : SSet.{u + 1}) _⦋0⦌}

omit [CharZero k] in
/-- An orthogonal object is supported. -/
theorem IsOrthogonalObject.mem {v} (hv : IsOrthogonalObject hi y x v) :
    v ∈ supportedModuleObjects Y N y := by
  obtain ⟨a, rfl, -⟩ := hv
  exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2

variable (hi) in
/-- A retraction onto a supported object gives one of the values. -/
theorem exists_retract_pointValues
    {b : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌}
    {v} (r : Retract (hoObj v) (hoObj b.1)) :
    ∃ a : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌,
      a.1 = v ∧ Nonempty (Retract (hoObj ((pointValues hi y).app _ a))
        (hoObj ((pointValues hi y).app _ b))) := by
  have hv : v ∈ supportedModuleObjects Y N y := IsCoherentWithSupport.of_retract
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 b.2) r.i r.r r.retract
  let R := algebraOf ((smoothPoints.algebra Y).app _ y)
  have := quasicategory_moduleCategory R
  let G := (hoFunctor.map
    (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y)).ι).toFunctor
  have : G.Full := full_mapHomotopyCategory_ι (C := moduleCategory R) _
  have : G.Faithful := faithful_mapHomotopyCategory_ι (C := moduleCategory R) _
  let a : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨v, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hv⟩
  obtain ⟨s, hs⟩ := G.map_surjective (X := hoObj a) (Y := hoObj b) r.i
  obtain ⟨t, ht⟩ := G.map_surjective (X := hoObj b) (Y := hoObj a) r.r
  have hst : s ≫ t = 𝟙 _ := G.map_injective (by
    rw [G.map_comp, hs, ht, G.map_id]
    exact r.retract)
  exact ⟨a, rfl, ⟨(Retract.mk s t hst).map (hoFunctor.map (pointValues hi y)).toFunctor⟩⟩

/-- Retracts of orthogonal objects are orthogonal. -/
theorem IsOrthogonalObject.of_retract {v w} (hw : IsOrthogonalObject hi y x w)
    (r : Retract (hoObj v) (hoObj w)) : IsOrthogonalObject hi y x v := by
  obtain ⟨b, rfl, hb⟩ := hw
  obtain ⟨a, rfl, ⟨r'⟩⟩ := exists_retract_pointValues hi r
  exact ⟨a, rfl, ⟨fun f g => (cancel_epi r'.r).1 (hb.elim _ _)⟩⟩

section

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)]
  (hZ : IsStableCategory (InfinityCat.fibre q y : SSet.{u + 1}))

include hZ

omit [CharZero k] hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- The object of a module without generators is zero. -/
theorem isZeroVertex_moduleObject_of_isEmpty {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (W : SemifreeModule R.1.obj) [IsEmpty W.basis] :
    IsZeroVertex (moduleCategory R) (moduleObject R W) :=
  have := quasicategory_moduleCategory R
  toModuleCategory_vertexOf W ▸ isZeroVertex_app_iso (moduleNerveIso R)
    (isZeroVertex_of_isEmpty (Z := (W : (semifreeModules R).Obj)) _ rfl)

/-- In a quotient by cells the middle module is orthogonal when the outer two are. -/
theorem IsOrthogonalObject.middle
    {L K P : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    {f : L.toDGModule ⟶ K.toDGModule} {g : K.toDGModule ⟶ P.toDGModule}
    {h : L.basis → K.basis} {e : P.basis → K.basis}
    (hq : SemifreeModule.IsCellQuotient f g h e)
    (hL : IsOrthogonalObject hi y x (moduleObject _ L))
    (hP : IsOrthogonalObject hi y x (moduleObject _ P)) :
    IsOrthogonalObject hi y x (moduleObject _ K) := by
  let R := algebraOf ((smoothPoints.algebra Y).app _ y)
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  have := InfinityCat.quasicategory_fullSubcomplex (X := moduleCategory R) (supportedModuleObjects Y N y)
  have hS := isStableCategory_supportedModulesFibre (Y := Y) (N := N) (y := y)
  have := hS.quasicategory
  have := hZ.quasicategory
  have hK : moduleObject R K ∈ supportedModuleObjects Y N y := by
    obtain ⟨cL, sL⟩ := (isCoherentWithSupport_moduleObject_iff L).1 hL.mem
    obtain ⟨cP, sP⟩ := (isCoherentWithSupport_moduleObject_iff P).1 hP.mem
    exact (isCoherentWithSupport_moduleObject_iff K).2
      ⟨hq.isCoherent_middle cL cP,
        (hq.mapSupport_middle_subset).trans (Set.union_subset sL sP)⟩
  obtain ⟨a, ha, hLx⟩ := hL
  obtain ⟨c, hc, hPx⟩ := hP
  obtain ⟨z, hz₀, hpo, h₀₀, h₁₀, h₁₁⟩ := exists_nullPushout_quotient hq
  let P₀ := supportedModuleObjects Y N y
  have hmem : ∀ v : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌, z.app _ v ∈ P₀ := by
    have hcorner : ∀ s t : Fin 2, z.app _ (unitSquareVertex s t) ∈ P₀ := by
      intro s t
      fin_cases s <;> fin_cases t
      · exact h₀₀ ▸ ha ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2
      · obtain ⟨W, hW⟩ := exists_eq_moduleObject (z.app _ (unitSquareVertex 0 1))
        let Z₀ : SemifreeModule R.1.obj :=
          SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
        have : IsEmpty Z₀.basis := ⟨fun b => (b : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
        obtain ⟨o⟩ := nonempty_iso_of_isZeroVertex (C := moduleCategory R) hz₀
          (isZeroVertex_moduleObject_of_isEmpty Z₀)
        exact IsCoherentWithSupport.of_iso (R := R) o
          (SemifreeModule.isCoherentWithSupport_of_isEmpty Z₀ _)
      · exact h₁₀ ▸ hK
      · exact h₁₁ ▸ hc ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 c.2
    rintro ⟨s, t⟩
    obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    exact hcorner s t
  let w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (InfinityCat.fullSubcomplex _ P₀ : SSet.{u + 1}) :=
    Subcomplex.lift z (InfinityCat.range_le_fullSubcomplex _ hmem)
  have hι := isFullInclusion_infinityCat_fullSubcomplex (X := moduleCategory R) P₀
  have hwpo : IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) :=
    hι.isPushoutSquare_of_comp hpo
  have hw₀ : IsZeroVertex _ (w.app _ (unitSquareVertex 0 1)) := hι.isZeroVertex_of_app hz₀
  have := isIso_supportedFibreMap Y N y
  let e₀ := asIso (supportedFibreMap Y N y)
  have hS₀ : IsStableCategory (InfinityCat.fullSubcomplex _ P₀ : SSet.{u + 1}) :=
    isStableCategory_of_iso e₀.symm hS
  let w' := w ≫ e₀.hom
  have hw' : IsPushoutSquare ((unitSquareTriangle 0 1).map w')
      ((unitSquareTriangle 1 0).map w') :=
    (isPushoutSquare_comp_iso_iff w e₀.hom).2 hwpo
  have hw'₀ : IsZeroVertex _ (w'.app _ (unitSquareVertex 0 1)) := isZeroVertex_app_iso e₀ hw₀
  let J := fibreMap i hi.2.2.2.1.choose y
  have hJ : SSet.IsRightExact J := IsIndCompletion.isRightExact (hi.2.2.2.1.choose_spec y)
    fun L _ => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hZ) L
  have hJpo : IsPushoutSquare ((unitSquareTriangle 0 1).map (w' ≫ J))
      ((unitSquareTriangle 1 0).map (w' ≫ J)) := by
    rw [isPushoutSquare_iff_squareSpan] at hw' ⊢
    have h' := (isRightExact_iff_isColimitCocone J).1 hJ _ _ _ hw'
    simp only [Category.assoc] at h'
    exact h'
  have hJ₀ : IsZeroVertex _ ((w' ≫ J).app _ (unitSquareVertex 0 1)) :=
    isZeroVertex_app_of_isRightExact hS hZ hJ hw'₀
  obtain ⟨D, hD, hDz⟩ := exists_cofibreDiagram_of_square hZ (w' ≫ J) hJ₀ hJpo
  obtain ⟨_, _, _, _, _, φ, -, hdist⟩ := exists_isTriangulated_hoFunctor _ hZ
  have hv : ∀ s t : Fin 2, D.app _ (cofiberShapeVertex s.castSucc t) =
      (pointValues hi y).app _ (w.app _ (unitSquareVertex s t)) := fun s t => by
    have h' := congrArg (fun m : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ _ =>
      m.app _ (unitSquareVertex s t)) hDz
    refine Eq.trans (congrArg (D.app _) (Prod.ext ?_ ?_)) h'
    · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; fin_cases s <;> rfl
    · exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
  have e00 : w.app _ (unitSquareVertex 0 0) = a := Subtype.ext (h₀₀.trans ha.symm)
  have e11 : w.app _ (unitSquareVertex 1 1) = c := Subtype.ext (h₁₁.trans hc.symm)
  have h₁ : Subsingleton (hoObj (D.app _ (cofiberShapeVertex 0 0)) ⟶ hoObj x) :=
    ((hv 0 0).trans (congrArg _ e00)).symm ▸ hLx
  have h₃ : Subsingleton (hoObj (D.app _ (cofiberShapeVertex 1 1)) ⟶ hoObj x) :=
    ((hv 1 1).trans (congrArg _ e11)).symm ▸ hPx
  have h₂ : Subsingleton (hoObj (D.app _ (cofiberShapeVertex 1 0)) ⟶ hoObj x) := by
    have hT := (hdist (hD.triangle φ)).2 ⟨D, hD, ⟨Iso.refl _⟩⟩
    refine subsingleton_of_forall_eq 0 fun m => ?_
    obtain ⟨m', hm'⟩ := Triangle.yoneda_exact₂ _ hT m (h₁.elim _ _)
    exact hm'.trans ((congrArg (_ ≫ ·) (h₃.elim m' 0)).trans comp_zero)
  exact ⟨w.app _ (unitSquareVertex 1 0), h₁₀, (hv 1 0) ▸ h₂⟩

omit hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- Retractions up to homotopy, of any degree, shift to retractions of objects. -/
theorem nonempty_retract_shift {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {M L : SemifreeModule R.1.obj} {n m d d' : ℤ}
    (a : DGModule.homCycles M.toDGModule L.toDGModule d)
    (b : DGModule.homCycles L.toDGModule M.toDGModule d') (hd : m + d' = n) (hdd : d + d' = 0)
    (h : homComp hdd (homClass b) (homClass a) = homId M.toDGModule) :
    Nonempty (Retract (hoObj (moduleObject R (M.shift m))) (hoObj (moduleObject R (L.shift n)))) := by
  obtain ⟨iM, rM, hrM, -⟩ := SemifreeModule.exists_shiftCycles M m
  obtain ⟨iL, rL, -, hiL⟩ := SemifreeModule.exists_shiftCycles L n
  let A : DGModule.homCycles (M.shift m).toDGModule (L.shift n).toDGModule 0 :=
    ⟨rL.1.comp (a.1.comp iM.1), DGModule.comp_mem_homCycles (show -m + d + n = 0 by omega) rL.2
      (DGModule.comp_mem_homCycles rfl a.2 iM.2)⟩
  let B : DGModule.homCycles (L.shift n).toDGModule (M.shift m).toDGModule 0 :=
    ⟨rM.1.comp (b.1.comp iL.1), DGModule.comp_mem_homCycles (show -n + d' + m = 0 by omega) rM.2
      (DGModule.comp_mem_homCycles rfl b.2 iL.2)⟩
  let c : DGModule.homCycles M.toDGModule M.toDGModule 0 :=
    ⟨b.1.comp a.1, DGModule.comp_mem_homCycles hdd b.2 a.2⟩
  have hc : homClass c = homClass (homCycleOfHom (𝟙 M.toDGModule)) :=
    ((DGModule.homComp_homClass hdd b a).symm.trans h).trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))
  refine nonempty_retract_of_homClass A B ?_
  have key := congrArg (fun z => homComp (show -m + m = 0 by omega) (homClass rM)
    (homComp (show -m + 0 = -m by omega) z (homClass iM))) hc
  simp only [DGModule.homComp_homClass] at key
  refine (DGModule.homComp_homClass _ _ _).trans (Eq.trans ?_ (key.trans ?_))
  · exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      congrArg (fun w => rM.1 (b.1 w)) (hiL (a.1 (iM.1 x)))))
  · exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => hrM x))

omit hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- A retract up to homotopy of an orthogonal module, of any degree, is orthogonal. -/
theorem IsOrthogonalModule.of_homClass
    {M L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj} {d d' : ℤ}
    (hL : IsOrthogonalModule hi y x L)
    (a : DGModule.homCycles M.toDGModule L.toDGModule d)
    (b : DGModule.homCycles L.toDGModule M.toDGModule d') (hdd : d + d' = 0)
    (h : homComp hdd (homClass b) (homClass a) = homId M.toDGModule) :
    IsOrthogonalModule hi y x M := fun m => by
  obtain ⟨r⟩ := nonempty_retract_shift (n := m + d') (m := m) a b rfl hdd h
  exact (hL (m + d')).of_retract r

omit hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- A retract up to homotopy of an orthogonal module is orthogonal. -/
theorem IsOrthogonalModule.of_retract
    {M L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hL : IsOrthogonalModule hi y x L) (a : M.toDGModule ⟶ L.toDGModule)
    (b : L.toDGModule ⟶ M.toDGModule)
    (h : homClass (homCycleOfHom (a ≫ b)) = homId M.toDGModule) :
    IsOrthogonalModule hi y x M :=
  hL.of_homClass (homCycleOfHom a) (homCycleOfHom b) (add_zero 0)
    ((DGModule.homComp_homClass _ _ _).trans (Eq.trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))) h))

omit hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- Shifts of orthogonal modules are orthogonal. -/
theorem IsOrthogonalModule.shift
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : IsOrthogonalModule hi y x M) (l : ℤ) : IsOrthogonalModule hi y x (M.shift l) := by
  obtain ⟨a, b, hba, -⟩ := SemifreeModule.exists_shiftCycles M l
  exact hM.of_homClass a b (neg_add_cancel l) ((DGModule.homComp_homClass _ _ _).trans
    (congrArg homClass (Subtype.ext (AddMonoidHom.ext hba))))

/-- A zero object is orthogonal when it is supported. -/
theorem isOrthogonalObject_of_isZeroVertex
    {v : (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))) _⦋0⦌}
    (hv : IsZeroVertex (moduleCategory _) v) (hmem : v ∈ supportedModuleObjects Y N y) :
    IsOrthogonalObject hi y x v := by
  have := quasicategory_moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))
  have hS := isStableCategory_supportedModulesFibre (Y := Y) (N := N) (y := y)
  have := hS.quasicategory
  have := hZ.quasicategory
  have := isIso_supportedFibreMap Y N y
  obtain ⟨a, rfl⟩ : ∃ a : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) :
      SSet.{u + 1}) _⦋0⦌, a.1 = v :=
    ⟨⟨v, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hmem⟩, rfl⟩
  have hι : SSet.IsFullInclusion (InfinityCat.fullSubcomplex
      (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
      (supportedModuleObjects Y N y)).ι := isFullInclusion_infinityCat_fullSubcomplex _
  have ha : IsZeroVertex _ a := hι.isZeroVertex_of_app (a := a) hv
  have hJ₀ : IsZeroVertex _ ((pointValues hi y).app _ a) := isZeroVertex_app_of_isRightExact hS hZ
    (IsIndCompletion.isRightExact (hi.2.2.2.1.choose_spec y) fun L _ =>
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hZ) L)
    (isZeroVertex_app_iso (asIso (supportedFibreMap Y N y)) ha)
  exact ⟨a, rfl, ⟨fun f g => (InfinityCat.isZero_hoObj hJ₀).eq_of_src f g⟩⟩

/-- A module without generators is orthogonal. -/
theorem isOrthogonalModule_of_isEmpty
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj) [IsEmpty M.basis] :
    IsOrthogonalModule hi y x M := fun n =>
  have : IsEmpty (M.shift n).basis := inferInstanceAs (IsEmpty M.basis)
  isOrthogonalObject_of_isZeroVertex hZ (isZeroVertex_moduleObject_of_isEmpty (M.shift n))
    (SemifreeModule.isCoherentWithSupport_of_isEmpty (M.shift n) (N y))

omit [CharZero k] hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- A map homotopic to the identity has its class. -/
theorem homClass_eq_of_homotopy {A : DGAlgCat.{u} k} {W : DGModule A} (m : W ⟶ W)
    {h : W.carrier →+ W.carrier} (hh : h ∈ DGModule.gradedHom W W 1)
    (he : ∀ v, m.toLinearMap v - v = W.d (h v) + h (W.d v)) :
    homClass (homCycleOfHom m) = homId W := by
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
    (AddSubgroup.mem_map.2 ⟨h, by rwa [zero_add], ?_⟩))
  refine AddMonoidHom.ext fun v => ?_
  rw [zero_add, DGModule.homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_one_zsmul, sub_neg_eq_add]
  exact (he v).symm

/-- **The orthogonal modules are closed under cofibres.** -/
theorem isCofibreClosed_isOrthogonalModule :
    SemifreeModule.IsCofibreClosed (IsOrthogonalModule hi y x) where
  quasiIso := fun {M L} f hf => by
    obtain ⟨g, ⟨h₁, hh₁, e₁⟩, h₂, hh₂, e₂⟩ := DGModule.exists_homotopy_inverse hf
    have hfg : homClass (homCycleOfHom (f ≫ g)) = homId M.toDGModule :=
      homClass_eq_of_homotopy (f ≫ g) hh₁ e₁
    have hgf : homClass (homCycleOfHom (g ≫ f)) = homId L.toDGModule :=
      homClass_eq_of_homotopy (g ≫ f) hh₂ e₂
    exact ⟨fun h => h.of_retract g f hgf, fun h => h.of_retract f g hfg⟩
  middle := fun {L K P f g h e} hq hL hP n => by
    obtain ⟨f', g', hq', -, -⟩ := hq.exists_shift n
    exact IsOrthogonalObject.middle hZ hq' (hL n) (hP n)
  quotient := fun {L K P f g h e} hq hL hK => by
    obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone
    obtain ⟨p, e', hq₁⟩ := L.exists_isCellQuotient_cone f
    refine IsOrthogonalModule.of_retract (L := SemifreeModule.cone f) (fun n => ?_) s j ?_
    · obtain ⟨f', g', hq', -, -⟩ := hq₁.exists_shift n
      exact IsOrthogonalObject.middle hZ hq' (hK n) (hL.shift 1 n)
    · exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun v =>
        congrArg (fun w => DGModule.Hom.toLinearMap w v) hsj))
  sub := fun {L K P f g h e} hq hK hP => by
    obtain ⟨s, j, hsj⟩ := hq.exists_retract_cone_proj
    obtain ⟨p, e', hq₁⟩ := K.exists_isCellQuotient_cone g
    refine IsOrthogonalModule.of_homClass (L := SemifreeModule.cone g) (fun n => ?_) s j
      (add_neg_cancel 1) hsj
    obtain ⟨f', g', hq', -, -⟩ := hq₁.exists_shift n
    exact IsOrthogonalObject.middle hZ hq' (hP n) (hK.shift 1 n)
  nonempty :=
    let M := SemifreeModule.sigma fun j : PEmpty.{u + 1} =>
      (j.elim : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj)
    have : IsEmpty M.basis := ⟨fun b => (b : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
    ⟨M, isOrthogonalModule_of_isEmpty hZ M⟩

omit hZ [IsNoetherianRing (CommDGAlgCat.zeroHomology (algebraOf ((smoothPoints.algebra Y).app _ y)).1)] in
/-- The object of an orthogonal module is orthogonal. -/
theorem IsOrthogonalModule.isOrthogonalObject
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    (hM : IsOrthogonalModule hi y x M) : IsOrthogonalObject hi y x (moduleObject _ M) := by
  obtain ⟨a, b, -, hab⟩ := SemifreeModule.exists_shiftCycles M 0
  obtain ⟨r⟩ := nonempty_retract_of_homClass (R := algebraOf ((smoothPoints.algebra Y).app _ y))
    b ⟨a.1, by simpa only [neg_zero] using a.2⟩ ((DGModule.homComp_homClass _ _ _).trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext hab))))
  exact (hM 0).of_retract r

/-- **Detection**: when every supported module is orthogonal to `x`, it is zero. -/
theorem isZeroVertex_of_forall_isOrthogonalModule
    (hx : ∀ M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj,
      M.toDGModule.IsCoherent → DG.mapSupport M ⊆ N y → IsOrthogonalModule hi y x M) :
    IsZeroVertex (InfinityCat.fibre q y : SSet.{u + 1}) x := by
  have hS := isStableCategory_supportedModulesFibre (Y := Y) (N := N) (y := y)
  have := hS.quasicategory
  have := hZ.quasicategory
  obtain ⟨z, hz⟩ := hZ.exists_zero
  have hz' := InfinityCat.isZero_hoObj hz
  suffices h : ∀ c, Subsingleton
      (hoObj ((fibreMap i hi.2.2.2.1.choose y).app _ c) ⟶ hoObj x) by
    have hiso : IsIso (hz'.from_ (hoObj x)) :=
      IsIndCompletion.isIso_of_bijective (hi.2.2.2.1.choose_spec y) hS hZ _ fun c =>
        ⟨fun f g _ => (h c).elim f g, fun g => ⟨hz'.from_ _ ≫ hz'.to_ _, hz'.eq_of_tgt _ g⟩⟩
    exact isZeroVertex_of_iso (asIso (hz'.from_ (hoObj x))).symm hz
  intro c
  have := isIso_supportedFibreMap Y N y
  obtain ⟨a, rfl⟩ : ∃ a, (supportedFibreMap Y N y).app _ a = c :=
    ⟨(inv (supportedFibreMap Y N y)).app _ c, by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.inv_hom_id]; rfl⟩
  obtain ⟨M, hM⟩ := exists_eq_moduleObject a.1
  have ha := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2
  obtain ⟨hc, hs⟩ := (isCoherentWithSupport_moduleObject_iff M).1 (hM ▸ ha)
  obtain ⟨b, hb, hbx⟩ := (hx M hc
    (DG.isCoherent_and_singularSupport_subset_iff.1 ⟨hc, hs⟩).2).isOrthogonalObject
  obtain rfl : b = a := Subtype.ext (hb.trans hM.symm)
  exact hbx

variable (hi) in
/-- The value of a shifted module is the suspension of the value. -/
theorem nonempty_shift_one_pointValues
    [HasShift (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1})) ℤ]
    (φ : SuspensionIso (InfinityCat.fibre q y : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1})) (1 : ℤ)))
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    {a c : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌}
    (ha : a.1 = moduleObject _ M) (hc : c.1 = moduleObject _ (M.shift 1)) :
    Nonempty ((hoObj ((pointValues hi y).app _ a))⟦(1 : ℤ)⟧ ≅
      hoObj ((pointValues hi y).app _ c)) := by
  have := quasicategory_moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))
  have hS := isStableCategory_supportedModulesFibre (Y := Y) (N := N) (y := y)
  have := hS.quasicategory
  have := hZ.quasicategory
  have := InfinityCat.quasicategory_fullSubcomplex
    (X := moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (supportedModuleObjects Y N y)
  obtain ⟨G, hG, h₀, h₁⟩ := isSuspension_shift_one M
  obtain ⟨⟨hz₀₁, hpo⟩, hz₁₀⟩ := (vertex_mem_fullSubcomplex_iff_pred _ _).1 hG
  unfold squareCorner at h₀ h₁
  have hcorner : ∀ s t : Fin 2,
      (homOfVertex G).app _ (unitSquareVertex s t) ∈ supportedModuleObjects Y N y := by
    have hzero : ∀ {v : (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y))) _⦋0⦌},
        IsZeroVertex (moduleCategory _) v → v ∈ supportedModuleObjects Y N y := fun hv => by
      let Z₀ : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj :=
        SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule _)
      have : IsEmpty Z₀.basis := ⟨fun b => (b : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
      obtain ⟨o⟩ := nonempty_iso_of_isZeroVertex (C := moduleCategory _) hv
        (isZeroVertex_moduleObject_of_isEmpty Z₀)
      exact IsCoherentWithSupport.of_iso (R := algebraOf ((smoothPoints.algebra Y).app _ y)) o
        (SemifreeModule.isCoherentWithSupport_of_isEmpty Z₀ _)
    intro s t
    fin_cases s <;> fin_cases t
    · exact h₀ ▸
        ha ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2
    · exact hzero hz₀₁
    · exact hzero hz₁₀
    · exact h₁ ▸
        hc ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 c.2
  let w : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (InfinityCat.fullSubcomplex
      (moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
      (supportedModuleObjects Y N y) : SSet.{u + 1}) :=
    Subcomplex.lift (homOfVertex G) (InfinityCat.range_le_fullSubcomplex _ (by
      rintro ⟨s, t⟩
      obtain ⟨s, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      exact hcorner s t))
  have hι := isFullInclusion_infinityCat_fullSubcomplex
    (X := moduleCategory (algebraOf ((smoothPoints.algebra Y).app _ y)))
    (supportedModuleObjects Y N y)
  have := isIso_supportedFibreMap Y N y
  have hpo' : IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ supportedFibreMap Y N y))
      ((unitSquareTriangle 1 0).map (w ≫ supportedFibreMap Y N y)) :=
    (isPushoutSquare_comp_iso_iff w _).2 (hι.isPushoutSquare_of_comp hpo)
  have hzero' : ∀ {v}, IsZeroVertex _ ((InfinityCat.fullSubcomplex _
      (supportedModuleObjects Y N y)).ι.app _ v) →
      IsZeroVertex (InfinityCat.fibre (supportedModulesProj Y N) y : SSet.{u + 1})
        ((supportedFibreMap Y N y).app _ v) := fun hv =>
    isZeroVertex_app_iso (asIso (supportedFibreMap Y N y)) (hι.isZeroVertex_of_app hv)
  have hJ : SSet.IsRightExact (fibreMap i hi.2.2.2.1.choose y) :=
    IsIndCompletion.isRightExact (hi.2.2.2.1.choose_spec y) fun L _ =>
      hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hZ) L
  obtain ⟨e⟩ := nonempty_shift_iso_of_isSuspension φ (isSuspension_map
    ((isRightExact_iff_isColimitCocone _).1 hJ _)
    (fun v hv => isZeroVertex_app_of_isRightExact hS hZ hJ hv)
    (isSuspension_of_square (w ≫ supportedFibreMap Y N y) (hzero' hz₀₁) (hzero' hz₁₀) hpo'))
  obtain rfl : a = w.app _ (unitSquareVertex 0 0) := Subtype.ext
    (ha.trans h₀.symm)
  obtain rfl : c = w.app _ (unitSquareVertex 1 1) := Subtype.ext
    (hc.trans h₁.symm)
  exact ⟨e⟩

/-- **Orthogonality from the translates**: a module with only zero maps from its value to all
translates of `x` is orthogonal to `x`. -/
theorem isOrthogonalModule_of_forall_shift
    [HasShift (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1})) ℤ]
    [Preadditive (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1})) n).Additive]
    (φ : SuspensionIso (InfinityCat.fibre q y : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (InfinityCat.fibre q y : SSet.{u + 1})) (1 : ℤ)))
    {M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}
    {a : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌}
    (ha : a.1 = moduleObject _ M)
    (h : ∀ (j : ℤ) (f : hoObj ((pointValues hi y).app _ a) ⟶ (hoObj x)⟦j⟧), f = 0) :
    IsOrthogonalModule hi y x M := by
  let P : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj → Prop := fun L =>
    ∃ b : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌,
      b.1 = moduleObject _ L ∧
        ∀ (j : ℤ) (f : hoObj ((pointValues hi y).app _ b) ⟶ (hoObj x)⟦j⟧), f = 0
  have hret : ∀ {L L' : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj},
      Nonempty (Retract (hoObj (moduleObject _ L)) (hoObj (moduleObject _ L'))) → P L' → P L := by
    rintro L L' ⟨r⟩ ⟨b, hb, hb0⟩
    obtain ⟨c, hc, ⟨r'⟩⟩ := exists_retract_pointValues hi (b := b) (v := moduleObject _ L) (hb ▸ r)
    exact ⟨c, hc, fun j f => (cancel_epi r'.r).1 ((hb0 j _).trans comp_zero.symm)⟩
  have hmem : ∀ {L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj} (n : ℤ), P L → moduleObject _ (L.shift n) ∈ supportedModuleObjects Y N y :=
    fun {L} n ⟨b, hb, _⟩ => by
      obtain ⟨hc, hs⟩ := (isCoherentWithSupport_moduleObject_iff L).1
        (hb ▸ (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 b.2)
      exact (isCoherentWithSupport_moduleObject_iff (L.shift n)).2
        (DG.isCoherent_and_singularSupport_subset_iff.2
          ⟨SemifreeModule.isCoherent_shift hc n, (DG.mapSupport_shift_subset n).trans
            (DG.isCoherent_and_singularSupport_subset_iff.1 ⟨hc, hs⟩).2⟩)
  have hsucc : ∀ {L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}, P L → P (L.shift 1) := by
    intro L hL
    obtain ⟨b, hb, hb0⟩ := id hL
    let c : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (hmem 1 hL)⟩
    obtain ⟨e⟩ := nonempty_shift_one_pointValues hi hZ φ (c := c) hb rfl
    refine ⟨c, rfl, fun j f => ?_⟩
    rw [← cancel_epi e.hom, comp_zero]
    refine (shiftFunctor _ (-1 : ℤ)).map_injective ?_
    rw [Functor.map_zero,
      ← cancel_mono ((shiftFunctorAdd' _ j (-1) (j + -1) rfl).inv.app (hoObj x)), zero_comp,
      ← cancel_epi ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).inv.app
        (hoObj ((pointValues hi y).app _ b))), comp_zero]
    exact hb0 _ _
  have hpred : ∀ {L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj}, P L → P (L.shift (-1)) := by
    intro L hL
    obtain ⟨b, hb, hb0⟩ := id hL
    let c : (InfinityCat.fullSubcomplex _ (supportedModuleObjects Y N y) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (hmem (-1) hL)⟩
    obtain ⟨i₁, r₁, hri, hir⟩ := SemifreeModule.exists_shiftCycles L (-1)
    obtain ⟨i₂, r₂, hri₂, -⟩ := SemifreeModule.exists_shiftCycles (L.shift (-1)) 1
    obtain ⟨r⟩ := nonempty_retract_of_homClass (R := algebraOf ((smoothPoints.algebra Y).app _ y))
      ⟨i₁.1.comp i₂.1, DGModule.comp_mem_homCycles (show -1 + -(-1) = (0 : ℤ) by omega) i₁.2 i₂.2⟩
      ⟨r₂.1.comp r₁.1, DGModule.comp_mem_homCycles (show -1 + 1 = (0 : ℤ) by omega) r₂.2 r₁.2⟩
      ((DGModule.homComp_homClass _ _ _).trans (congrArg homClass (Subtype.ext
        (AddMonoidHom.ext fun v => (congrArg r₂.1 (hri (i₂.1 v))).trans (hri₂ v)))))
    obtain ⟨c', hc', ⟨r'⟩⟩ := exists_retract_pointValues hi (b := b)
      (v := moduleObject _ ((L.shift (-1)).shift 1)) (hb ▸ r)
    obtain ⟨e⟩ := nonempty_shift_one_pointValues hi hZ φ (a := c) rfl hc'
    refine ⟨c, rfl, fun j f => ?_⟩
    refine (shiftFunctor _ (1 : ℤ)).map_injective ?_
    rw [Functor.map_zero,
      ← cancel_mono ((shiftFunctorAdd' _ j 1 (j + 1) rfl).inv.app (hoObj x)), zero_comp,
      ← cancel_epi e.inv, comp_zero]
    exact (cancel_epi r'.r).1 ((hb0 _ _).trans comp_zero.symm)
  have hadd : ∀ {L : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _ y)).1.obj} (n m : ℤ), P ((L.shift n).shift m) → P (L.shift (n + m)) := by
    intro L n m hL
    obtain ⟨i', r', hri', hir'⟩ := SemifreeModule.exists_shiftCycles L n
    exact hret (nonempty_retract_shift (n := m) (m := n + m) r' i' (by omega) (add_neg_cancel n)
      ((DGModule.homComp_homClass _ _ _).trans
        (congrArg homClass (Subtype.ext (AddMonoidHom.ext hir'))))) hL
  have hall : ∀ n : ℤ, P (M.shift n) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      obtain ⟨i', r', hri', -⟩ := SemifreeModule.exists_shiftCycles M 0
      exact hret (nonempty_retract_of_homClass (R := algebraOf ((smoothPoints.algebra Y).app _ y))
        ⟨i'.1, by simpa only [neg_zero] using i'.2⟩ r' (by
          exact (DGModule.homComp_homClass _ _ _).trans
            (congrArg homClass (Subtype.ext (AddMonoidHom.ext hri')))))
        ⟨a, ha, h⟩
    | succ n ih => exact hadd n 1 (hsucc ih)
    | pred n ih => exact sub_eq_add_neg (-(n : ℤ)) 1 ▸ hadd (-(n : ℤ)) (-1) (hpred ih)
  intro n
  obtain ⟨b, hb, hb0⟩ := hall n
  refine ⟨b, hb, ⟨fun f g => ?_⟩⟩
  rw [← cancel_mono ((shiftFunctorZero _ ℤ).inv.app (hoObj x))]
  exact (hb0 0 _).trans (hb0 0 _).symm

end

end DerivedGeometry.Prestack

end
