import Canon.CobordismSingularities.Proofs.Looping.Cells
import Canon.CobordismSingularities.Proofs.Looping.Generator
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation

/-!
# The right Kan extension is the looping at `⟨1⟩`

For a target `C`, the comparison of the right Kan extension of its model along `deloopIndex`
with the looping with no base point is a weak equivalence at each `(⟨1⟩, K)`: both are maps out
of the collapse of the arrows over `K`, the second with the collapsed part replaced by the two
ends of the arrows, which are local in it.

## Main results

* `CobordismSingularities.Looping.isLocal_endsLift`: the ends are local in the collapsed part.
* `CobordismSingularities.Looping.isWeakEquivalence_loopRanToLoopCells_app`: the comparison.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat CobordismLow HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace CobordismSingularities.Looping

variable {d : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)}

/-! ### The counit and mapping spaces -/

/-- The value of the right Kan extension of a diagram as the maps out of the restriction of a
corepresentable. -/
def loopRanMapSpace (i : Local.Index d) (M : Local.Diagram (d + 1)) :
    (loopRan M).obj i ≅ Canon.mapSpace (deloopIndex d ⋙ Local.corep i) M :=
  (Canon.mapSpace.evalCorep i (loopRan M)).symm ≪≫
    Canon.mapSpace.adjointIso (loopRanAdjunction d) (Local.corep i) M

/-- Restriction along `restrictElement f` is the map of `f` followed by the counit. -/
theorem loopRanMapSpace_precomp {i : Local.Index d} {j : Local.Index (d + 1)}
    (f : i ⟶ (deloopIndex d).obj j) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (d + 1)) :
    (loopRanMapSpace i (Local.model C)).hom ≫
        Canon.mapSpace.precomp (restrictElement f) (Local.model C) ≫ (Local.evalModel C j).hom =
      (loopRan (Local.model C)).map f ≫
        ((loopRanAdjunction d).counit.app (Local.model C)).app j := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
  let M := Local.model C
  show (((loopRanAdjunction d).counit.app M).app j).app l
      (((loopRan M).map (f ≫ (deloopIndex d).map (𝟙 j))).app l
        (((loopRan M).obj i).map
          (SSet.stdSimplex.objEquiv (Canon.mapSpace.idSimplex.{0} l)).op y)) =
    (((loopRanAdjunction d).counit.app M).app j).app l (((loopRan M).map f).app l y)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  congr 2
  exact ((loopRan M).obj i).map_id_apply l y

/-- The counit of the delooping of the right Kan extension at a level. -/
theorem deloopingRanCounit_app_app (M : Local.Diagram (d + 1)) (m : SegalGamma)
    (L : (Fin (d + 1) → SimplexCategory)ᵒᵖ) :
    ((deloopingRanCounit M).app m).app L = ((loopRanAdjunction d).counit.app M).app (m, L) := by
  simp [deloopingRanCounit, uncurryDeloopingIso, Functor.currying, delooping]
  exact (Category.id_comp _).trans (Category.id_comp _)

/-! ### The ends of the arrows -/

variable (K : Fin d → SimplexCategory)

/-- An end of the arrows over `K`, with any labels. -/
def endAt (m : ℕ) (i : Fin 2) :
    Local.Index.mk m ((consFunctor d).obj (⦋1⦌, K)) ⟶
      Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K)) :=
  Prod.mkHom (𝟙 _)
    ((consFunctor d).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 K))).op

/-- Both ends of the arrows over `K`. -/
def endsMap (m : ℕ) :
    Local.sigmaDiagram (fun _ : Fin 2 ↦ Local.corep
        (Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K)))) ⟶
      Local.corep (Local.Index.mk m ((consFunctor d).obj (⦋1⦌, K))) :=
  Local.sigmaDesc fun i ↦ Local.corepMap (endAt K m i)

/-- The two ends are disjoint and each is embedded. -/
theorem endsMap_injective (m : ℕ) {x : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ} :
    Function.Injective (((endsMap K m).app x).app l) := by
  rintro ⟨i, a⟩ ⟨i', a'⟩ e
  have e' : endAt K m i ≫ (show Local.Index.mk m _ ⟶ x from a) =
      endAt K m i' ≫ (show Local.Index.mk m _ ⟶ x from a') := e
  have h₀ := congrArg (fun t : Local.Index.mk m ((consFunctor d).obj (⦋1⦌, K)) ⟶ x ↦
    ((t.2.unop 0).toOrderHom 0 : Fin 2)) e'
  obtain rfl : i = i' := h₀
  refine congrArg (Sigma.mk i) (Prod.ext
    ((Category.id_comp _).symm.trans ((congrArg Prod.fst e').trans (Category.id_comp _)))
    (Quiver.Hom.unop_inj (funext (Fin.cases (SimplexCategory.isTerminalZero.hom_ext _ _)
      fun j ↦ ?_))))
  exact (Category.comp_id ((show Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K)) ⟶ x
      from a).2.unop j.succ)).symm.trans ((congrArg (fun t :
    Local.Index.mk m ((consFunctor d).obj (⦋1⦌, K)) ⟶ x ↦ t.2.unop j.succ) e').trans
      (Category.comp_id ((show Local.Index.mk m ((consFunctor d).obj (⦋0⦌, K)) ⟶ x
        from a').2.unop j.succ)))

/-- The ends lie in the collapsed part. -/
theorem endsMap_mem {x : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.sigmaDiagram fun _ : Fin 2 ↦ Local.corep (objectAt K)).obj x).obj l) :
    (collapsedPart K).Mem (((endsMap K 1).app x).app l z) := by
  refine Or.inl ((cutIndex_comp _ _ _).trans ?_)
  exact (congrArg (cutIndex _) (Subsingleton.elim (α := Fin 1) _ 0)).trans (cutIndex_zero _)

/-- A head with no gap is constant. -/
theorem exists_eq_const_of_cutIndex {a : SimplexCategory} {h : a ⟶ ⦋1⦌}
    (he : cutIndex h.toOrderHom (1 : Fin 2) = 0) :
    ∃ i, h = SimplexCategory.const a ⦋1⦌ i := by
  suffices ∀ j j', h.toOrderHom j = h.toOrderHom j' from
    ⟨h.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ this j 0))⟩
  intro j j'
  let S := Finset.univ.filter fun i ↦ h.toOrderHom i < (1 : Fin 2)
  have hval : S.card % (a.len + 1) = 0 := congrArg Fin.val he
  have key : ∀ u v : Fin 2, (u < 1 ↔ v < 1) → u = v := by decide
  refine key _ _ ?_
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · have hS : ∀ i, ¬ h.toOrderHom i < (1 : Fin 2) := fun i hi ↦
      (Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 h0)) i
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    exact iff_of_false (hS j) (hS j')
  · have hle : S.card ≤ a.len + 1 := (Finset.card_le_univ S).trans (le_of_eq (Fintype.card_fin _))
    have hS : S = Finset.univ := Finset.eq_univ_of_card _ <| (le_antisymm hle
      (Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hval))).trans (Fintype.card_fin _).symm
    have hi : ∀ i, h.toOrderHom i < (1 : Fin 2) := fun i ↦
      (Finset.mem_filter.1 (hS.symm ▸ Finset.mem_univ i : i ∈ S)).2
    exact iff_of_true (hi j) (hi j')

/-- The index of the arrows of the unit over `K`. -/
abbrev unitArrowAt : Local.Index (d + 1) := Local.Index.mk 0 ((consFunctor d).obj (⦋1⦌, K))

/-- The arrows of the unit among the arrows. -/
def toUnitArrowAt : arrowAt K ⟶ unitArrowAt K :=
  Prod.mkHom (toOrigin (1 : ℕ) 0) (𝟙 _)

/-- At `⟨0⟩` the maps out of a corepresentable diagram form a contractible space. -/
theorem isWeakEquivalence_terminalFrom_corep_zero (hC : Local.IsTarget C)
    (k : Fin (d + 1) → SimplexCategory) :
    Canon.IsWeakEquivalence
      (terminal.from (Canon.mapSpace (Local.corep (Local.Index.mk 0 k)) (Local.model C))) := by
  have := Local.isIso_terminalFrom_mapSpace
    (X := (Local.Sub.empty (Local.corep (Local.Index.mk 0 k))).toDiagram)
    (fun _ _ ↦ ⟨fun x ↦ x.2⟩) (Local.model C)
  have h := ((Local.isLocal_empty_corep k).isWeakEquivalence hC).comp
    (Canon.IsWeakEquivalence.of_isIso (terminal.from (Canon.mapSpace
      (Local.Sub.empty (Local.corep (Local.Index.mk 0 k))).toDiagram (Local.model C))))
  rwa [terminal.comp_from] at h

/-- The ends of the arrows of the unit are local. -/
theorem isLocal_endsMap_zero : Local.IsLocal (endsMap K 0) :=
  Local.isLocal_iff.2 fun C hC ↦ by
    let P := fun _ : Fin 2 ↦ Local.corep (Local.Index.mk 0 ((consFunctor d).obj (⦋0⦌, K)))
    let Z := fun i : Fin 2 ↦ Canon.mapSpace (P i) (Local.model C)
    have := Local.isIso_mapSpace_sigma P (Local.model C)
    have hT : IsTerminal (∏ᶜ fun _ : Fin 2 ↦ (⊤_ SSet.{0})) :=
      IsTerminal.ofUniqueHom (fun X ↦ Pi.lift fun _ ↦ terminal.from X)
        fun X m ↦ Pi.hom_ext _ _ fun _ ↦ terminal.hom_ext _ _
    have : IsIso (terminal.from (∏ᶜ fun _ : Fin 2 ↦ (⊤_ SSet.{0}))) :=
      isIso_of_isTerminal hT terminalIsTerminal _
    have h := ((Canon.IsWeakEquivalence.of_isIso (Pi.lift fun i ↦ Canon.mapSpace.precomp
      (Local.sigmaι (X := P) i) (Local.model C))).comp (Canon.isWeakEquivalence_piMap
        (fun i ↦ terminal.from (Z i))
        fun _ ↦ isWeakEquivalence_terminalFrom_corep_zero hC _)).comp
      (Canon.IsWeakEquivalence.of_isIso (terminal.from (∏ᶜ fun _ : Fin 2 ↦ (⊤_ SSet.{0}))))
    rw [terminal.comp_from] at h
    refine (Canon.IsWeakEquivalence.comp_iff_left h).1 ?_
    rw [terminal.comp_from]
    exact isWeakEquivalence_terminalFrom_corep_zero hC _

/-- Both ends of the arrows, in the collapsed part. -/
def endsLift : Local.sigmaDiagram (fun _ : Fin 2 ↦ Local.corep (objectAt K)) ⟶
    (collapsedPart K).toDiagram :=
  Local.Sub.lift (endsMap K 1) (collapsedPart K) (endsMap_mem K)

/-- **The ends are local in the collapsed part.**  The rest of it consists of the arrows of the
unit, which meet the ends in their own ends, and both of these are locally empty. -/
theorem isLocal_endsLift : Local.IsLocal (endsLift K) := by
  let Q := Local.Sub.range (endsMap K 1)
  let φ := Local.corepMap (toUnitArrowAt K)
  have hQ : Q ≤ collapsedPart K := by
    rintro x l z ⟨y, rfl⟩
    exact endsMap_mem K y
  have hS : ∀ {x : Local.Index (d + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((Local.sigmaDiagram fun _ : Fin 2 ↦ Local.corep (unitAt K)).obj x).obj l),
      (Local.Sub.preimage φ Q).Mem (((endsMap K 0).app x).app l z) := by
    rintro x l ⟨i, b⟩
    refine ⟨⟨i, (Prod.mkHom (toOrigin (1 : ℕ) 0) (𝟙 _) : objectAt K ⟶ unitAt K) ≫
      (show unitAt K ⟶ x from b)⟩, ?_⟩
    let b' : unitAt K ⟶ x := b
    let o : objectAt K ⟶ unitAt K := Prod.mkHom (toOrigin (1 : ℕ) 0) (𝟙 _)
    show endAt K 1 i ≫ o ≫ b' = toUnitArrowAt K ≫ endAt K 0 i ≫ b'
    have h : endAt K 1 i ≫ o = toUnitArrowAt K ≫ endAt K 0 i :=
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ b') h).trans (Category.assoc _ _ _))
  have := Local.Sub.isIso_lift (endsMap K 0) (Local.Sub.preimage φ Q) hS
    (fun {_ _} ↦ endsMap_injective K 0) fun {x l} z ⟨⟨i, a⟩, ha⟩ ↦ by
      refine ⟨⟨i, (Prod.mkHom (SegalGamma.unitHom x.1)
        (show objectAt K ⟶ x from a).2 : unitAt K ⟶ x)⟩, ?_⟩
      refine Prod.ext (SegalGamma.hom_zero_ext _ _) ?_
      exact (congrArg Prod.snd (show endAt K 1 i ≫ (show objectAt K ⟶ x from a) =
        toUnitArrowAt K ≫ (show unitArrowAt K ⟶ x from z) from ha)).trans (Category.id_comp _)
  have hloc : Local.IsLocal (Local.Sub.homOfLE hQ) := by
    refine Local.Sub.isLocal_of_attach φ hQ (fun {x l} z ↦ Or.inr ?_)
      (fun {x l} z hz ↦ ?_) (fun {x l} y y' _ _ e ↦ ?_)
      ((Local.isLocal_of_isIso (Local.Sub.lift (endsMap K 0) (Local.Sub.preimage φ Q) hS)
        ).of_comp_left (isLocal_endsMap_zero K))
    · exact (show unitArrowAt K ⟶ x from z).1.hom.map_point
    · let ψ : arrowAt K ⟶ x := z
      rcases hz with h | h
      · obtain ⟨i, hi⟩ := exists_eq_const_of_cutIndex h
        refine Or.inl ⟨⟨i, (Prod.mkHom ψ.1 (show x.2.unop ⟶ _ from fun j ↦
          Fin.cases (SimplexCategory.const _ ⦋0⦌ 0) (fun j ↦ ψ.2.unop j.succ) j).op :
            objectAt K ⟶ x)⟩, ?_⟩
        refine Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext (Fin.cases ?_
          fun j ↦ Category.comp_id (ψ.2.unop j.succ))))
        exact hi.symm
      · refine Or.inr ⟨(Prod.mkHom (SegalGamma.unitHom x.1) ψ.2 : unitArrowAt K ⟶ x), ?_⟩
        refine Prod.ext (hom_one_ext ?_) (Category.id_comp _)
        exact ((SegalGamma.unitHom x.1).hom.map_point).trans h.symm
    · exact Prod.ext (SegalGamma.hom_zero_ext _ _)
        ((Category.id_comp _).symm.trans ((congrArg Prod.snd e).trans (Category.id_comp _)))
  let q := Local.Sub.lift (endsMap K 1) Q (fun {x l} z ↦ (⟨z, rfl⟩ : Q.Mem _))
  have : IsIso q := Local.Sub.isIso_lift (endsMap K 1) Q _
    (fun {_ _} ↦ endsMap_injective K 1) fun _ h ↦ h
  have e : q ≫ Local.Sub.homOfLE hQ = endsLift K := by
    refine (cancel_mono (collapsedPart K).ι).1 ?_
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) (Local.Sub.homOfLE_ι hQ)).trans
      ((Local.Sub.lift_ι (endsMap K 1) Q _).trans
        (Local.Sub.lift_ι (endsMap K 1) (collapsedPart K) (endsMap_mem K)).symm))
  exact e ▸ (Local.isLocal_of_isIso q).comp hloc

/-! ### The comparison -/

/-- A product over two indices is a binary product. -/
theorem isIso_lift_piTwo (P : Fin 2 → SSet.{0}) : IsIso (lift (Pi.π P 0) (Pi.π P 1)) :=
  ⟨Pi.lift (Fin.cases (fst _ _) fun i ↦ match i with | 0 => snd _ _),
    Pi.hom_ext _ _ fun i ↦ by
      rw [Category.assoc, Pi.lift_π, Category.id_comp]
      fin_cases i
      exacts [lift_fst _ _, lift_snd _ _],
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; rfl)⟩

/-- The diagonal of a contractible space is a weak equivalence. -/
theorem isWeakEquivalence_lift_id {U : SSet.{0}}
    (h : Canon.IsWeakEquivalence (terminal.from U)) :
    Canon.IsWeakEquivalence (lift (𝟙 U) (𝟙 U)) := by
  have hT : IsTerminal ((⊤_ SSet.{0}) ⊗ ⊤_ SSet.{0}) :=
    IsTerminal.ofUniqueHom (fun X ↦ lift (terminal.from X) (terminal.from X))
      fun X m ↦ CartesianMonoidalCategory.hom_ext _ _ (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have : IsIso (terminal.from ((⊤_ SSet.{0}) ⊗ ⊤_ SSet.{0})) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  have hp := (h.tensorHom h).comp
    (Canon.IsWeakEquivalence.of_isIso (terminal.from ((⊤_ SSet.{0}) ⊗ ⊤_ SSet.{0})))
  rw [terminal.comp_from] at hp
  refine (Canon.IsWeakEquivalence.comp_iff_left hp).1 ?_
  rwa [terminal.comp_from]

/-- An end of the unit is the unit of the end. -/
theorem toUnitAt_endAt (i : Fin 2) :
    toUnitAt K ≫ endAt K 1 i = Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 _) :=
  Prod.ext (Category.comp_id _) (Quiver.Hom.unop_inj (funext (Fin.cases
    (SimplexCategory.isTerminalZero.hom_ext _ _) fun j ↦ Category.comp_id (𝟙 (K j)))))

/-- **The right Kan extension is the looping at `⟨1⟩`.** -/
theorem isWeakEquivalence_loopRanToLoopCells_app (hC : Local.IsTarget C) :
    Canon.IsWeakEquivalence
      (((loopRanToLoopCells (Local.model C)).app (1 : ℕ)).app (op K)) := by
  let M := Local.model C
  let ev := Local.evalModel C
  let pre {X Y : Local.Diagram (d + 1)} (f : X ⟶ Y) := Canon.mapSpace.precomp f M
  let Z := fun _ : Fin 2 ↦ Canon.mapSpace (Local.corep (objectAt K)) M
  let κ := Pi.lift fun i : Fin 2 ↦ Canon.mapSpace.precomp
    (Local.sigmaι (X := fun _ : Fin 2 ↦ Local.corep (objectAt K)) i) M
  have : IsIso κ := Local.isIso_mapSpace_sigma _ M
  have := isIso_lift_piTwo Z
  let e := fun i : Fin 2 ↦ Local.corepMap (endAt K 1 i)
  let γ : Canon.mapSpace (collapsedPart K).toDiagram M ⟶
      M.obj (objectAt K) ⊗ M.obj (objectAt K) :=
    pre (endsLift K) ≫ κ ≫ lift (Pi.π Z 0) (Pi.π Z 1) ≫
      ((ev (objectAt K)).hom ⊗ₘ (ev (objectAt K)).hom)
  let u : unitAt K ⟶ objectAt K := Prod.mkHom (SegalGamma.unitHom (1 : ℕ)) (𝟙 _)
  have hι : ∀ i, pre (collapsedPart K).ι ≫ pre (endsLift K) ≫ Canon.mapSpace.precomp
      (Local.sigmaι i) M = pre (e i) := fun i ↦ by
    simp only [pre, ← Canon.mapSpace.precomp_comp, Category.assoc]
    rfl
  have hγ₀ : γ ≫ fst _ _ = pre (endsLift K) ≫ Canon.mapSpace.precomp (Local.sigmaι 0) M ≫
      (ev (objectAt K)).hom := by
    simp [γ, κ, Z]
  have hγ₁ : γ ≫ snd _ _ = pre (endsLift K) ≫ Canon.mapSpace.precomp (Local.sigmaι 1) M ≫
      (ev (objectAt K)).hom := by
    simp [γ, κ, Z]
  have hf : pre (collapsedPart K).ι ≫ γ =
      (ev (arrowAt K)).hom ≫ lift (M.map (endAt K 1 0)) (M.map (endAt K 1 1)) := by
    ext1
    · rw [Category.assoc, hγ₀, Category.assoc, lift_fst, reassoc_of% (hι 0)]
      exact Local.precomp_evalModel _
    · rw [Category.assoc, hγ₁, Category.assoc, lift_snd, reassoc_of% (hι 1)]
      exact Local.precomp_evalModel _
  have hu : ∀ i, pre (Local.corepMap (toUnitAt K)) ≫ pre (e i) ≫ (ev (objectAt K)).hom =
      (ev (unitAt K)).hom ≫ M.map u := fun i ↦ by
    rw [Local.precomp_evalModel, ← Category.assoc, Local.precomp_evalModel,
      Category.assoc, ← M.map_comp, toUnitAt_endAt]
  have hg : pre ((collapsedPart K).ι ≫ Local.corepMap (toUnitAt K)) ≫ γ =
      ((ev (unitAt K)).hom ≫ lift (𝟙 _) (𝟙 _)) ≫ (M.map u ⊗ₘ M.map u) := by
    simp only [pre, Canon.mapSpace.precomp_comp, Category.assoc, lift_map, Category.id_comp]
    ext1
    · rw [Category.assoc, Category.assoc, hγ₀, Category.assoc, lift_fst]
      simp only [pre] at hι hu
      rw [reassoc_of% (hι 0)]
      exact hu 0
    · rw [Category.assoc, Category.assoc, hγ₁, Category.assoc, lift_snd]
      simp only [pre] at hι hu
      rw [reassoc_of% (hι 1)]
      exact hu 1
  have : ∀ X, SSet.KanComplex (Canon.mapSpace X M) := Local.kanComplex_mapSpace_model hC
  have : ∀ j, SSet.KanComplex (M.obj j) := (Local.isInjectivelyFibrant_model hC).kanComplex_obj
  have : ∀ j j', SSet.KanComplex (M.obj j ⊗ M.obj j') := fun j j' ↦
    Canon.kanComplex_tensor
  have : Fibration (pre (collapsedPart K).ι) := Local.fibration_precomp_model _ hC
  have sq := Canon.mapSpace.isPullback_precomp (isPushout_generator K) M
  have hlift := (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq)
  have hU : Canon.IsWeakEquivalence (terminal.from (M.obj (unitAt K))) :=
    (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso
      (ev (unitAt K)).hom)).1 (terminal.comp_from (ev (unitAt K)).hom ▸
        isWeakEquivalence_terminalFrom_corep_zero hC _)
  have hγ : Canon.IsWeakEquivalence γ :=
    ((isLocal_endsLift K).isWeakEquivalence hC).comp
      ((Canon.IsWeakEquivalence.of_isIso κ).comp ((Canon.IsWeakEquivalence.of_isIso _).comp
        ((Canon.IsWeakEquivalence.of_isIso _).tensorHom (Canon.IsWeakEquivalence.of_isIso _))))
  have hm := (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso (ev (arrowAt K)).hom))
      ((Bridge.isWeakEquivalence_iff _).1
        ((Canon.IsWeakEquivalence.of_isIso (ev (unitAt K)).hom).comp
          (isWeakEquivalence_lift_id hU)))
      ((Bridge.isWeakEquivalence_iff _).1 hγ) hf hg)
  have key := (Canon.IsWeakEquivalence.of_isIso (loopRanMapSpace (Local.Index.mk 1 K) M).hom).comp
    (hlift.comp hm)
  have ha := loopRanMapSpace_precomp (cellArrow K) C
  have hb := loopRanMapSpace_precomp (baseArrow K) C
  rw [hoPullback.lift_map, hoPullback.comp_lift] at key
  refine Eq.mp (congrArg Canon.IsWeakEquivalence ?_) key
  dsimp only [loopRanToLoopCells, loopCellsMap, NUpleSimplicialSpace.relHomMap, toLoopCells,
    toLoopCellsApp, NatTrans.comp_app, hoPullbackFunctor.lift, hoPullbackFunctor.map]
  erw [NatTrans.comp_app]
  dsimp only
  refine Eq.trans ?_ (hoPullback.lift_map _ _ _ _ _ _).symm
  refine hoPullback.lift_congr _ ?_ ?_
  · refine ha.trans ?_
    show _ = (𝟙 _ ≫ (loopRan M).map (cellArrow K) ≫ 𝟙 _) ≫
      ((deloopingRanCounit M).app (1 : ℕ)).app _
    rw [deloopingRanCounit_app_app, Category.id_comp, Category.comp_id]
  · let c₀ := (loopRan M).map (baseArrow K) ≫ 𝟙 _
    let c₁ : (loopRan M).obj ((deloopIndex d).obj (unitAt K)) ⟶ M.obj (unitAt K) :=
      ((deloopingRanCounit M).app (0 : ℕ)).app (op ((consFunctor d).obj (⦋0⦌, K)))
    have hc : c₀ ≫ c₁ = (loopRan M).map (baseArrow K) ≫
        ((loopRanAdjunction d).counit.app M).app (unitAt K) :=
      congrArg₂ (· ≫ ·) (Category.comp_id _) (deloopingRanCounit_app_app M _ _)
    show _ = lift c₀ c₀ ≫ (c₁ ⊗ₘ c₁)
    rw [lift_map, hc, ← hb]
    exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((comp_lift _ _ _).trans (by rw [Category.comp_id]; rfl)))

end CobordismSingularities.Looping
