/-
Maps of index sets onto one index lift with cofinal cylinders of disks.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision.Proofs.SmallDisks.Contractible
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Cylinder
import Canon.Bridge.Proofs.StratifiedFactorization.SplittingDisks
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.StratifiedFactorization.ExhaustiveEdge
import Canon.Lemmas.StratifiedFactorization.MarkedFilling

/-!
# Lifts with cofinal cylinders of disks

Let `α` send finitely many indices to one.  Over the splittings along `α` families of
`B`-manifolds on the sources have coCartesian lifts to their targets.  These together with the
discarded members are right fibred over the targets and discarded members, and the disks on one
side are the disks on the other.  So at every family the disks over its members are cofinal both
in the disks over it and, the disks over each discarded member being weakly contractible, in the
disks over the disjoint union.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2;
Lurie, *Higher algebra*, proof of Theorem 5.5.2.5.

## Main results

* `BManifold.structuredSplitting`: splittings with structures on their sources.
* `BManifold.exists_lift_hasCofinalCylinder`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  SimplicialCategory SSet Topology InfinityCat Topology.SnglrFam Limits
open InfinityCat.DiskKanExtension
open Canon.RelativeExtension

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)
  {n : ℕ} (α : Fin n → Option (Fin 1))

/-- The splittings along `α` with structures on their sources. -/
abbrev structuredSplitting : SSet.{1} :=
  Limits.pullback (Splitting.srcMap α) (fibreBase (forgetOn B P) n)

/-- The splitting of a structured splitting. -/
abbrev structuredSplitting.base : structuredSplitting B P α ⟶ SimplicialNerve (Splitting α) :=
  pullback.fst _ _

/-- The source with structures of a structured splitting. -/
abbrev structuredSplitting.source :
    structuredSplitting B P α ⟶ (fibre (familyProj (forgetOn B P)) (NFin.pt n) : SSet.{1}) :=
  pullback.snd _ _

variable {B P α}

/-- The splitting of a structured splitting has the underlying family of its source as source. -/
theorem structuredSplitting.srcMap_base {d : SimplexCategoryᵒᵖ}
    (z : (structuredSplitting B P α).obj d) :
    (Splitting.srcMap α).app d ((structuredSplitting.base B P α).app d z) =
      (fibreBase (forgetOn B P) n).app d ((structuredSplitting.source B P α).app d z) :=
  ConcreteCategory.congr_hom (congr_app (pullback.condition (f := Splitting.srcMap α)
    (g := fibreBase (forgetOn B P) n)) d) z

/-- The structured splittings are right fibred over the sources with structures. -/
theorem structuredSplitting.isRightFibration_source :
    SSet.IsRightFibration_o (structuredSplitting.source B P α) :=
  SSet.IsRightFibration_o.of_isPullback (IsPullback.of_hasPullback _ _)
    Splitting.isRightFibration_srcMap

/-- The structured splittings are right fibred over the splittings. -/
theorem structuredSplitting.isRightFibration_base [IsManifoldProperty P]
    [Quasicategory snglrNerve] :
    SSet.IsRightFibration_o (structuredSplitting.base B P α) :=
  SSet.IsRightFibration_o.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (isRightFibration_fibreBase (forgetOn_isRightFibration B P) n)

/-- A family with structures over `⟨n⟩` is the source of the splitting into disjoint unions. -/
theorem exists_structuredSplitting (α : Fin n → Option (Fin 1))
    (x : (fibre (familyProj (forgetOn B P)) (NFin.pt n) : SSet.{1}) _⦋0⦌) :
    ∃ a : (structuredSplitting B P α) _⦋0⦌, (structuredSplitting.source B P α).app _ a = x := by
  obtain ⟨X, hX⟩ := exists_eq_famVertex x.1.base
  obtain ⟨m, M⟩ := X
  obtain rfl : m = n := by
    have h := (isOverPt_base (forgetOn B P) x.2).card ⟨0⟩
    rwa [hX] at h
  let s : Splitting α :=
    { src := M
      tgt := (push (ofFn M) α).2
      hom := pushHom (ofFn M) α
      index_hom := rfl
      exists_eq := fun j y => ⟨y.1.1, y.1.2, y.2, rfl⟩ }
  let S : (SimplicialNerve (Splitting α)) _⦋0⦌ :=
    (CoherentNerve.ofNerve (Splitting α)).app (op ⦋0⦌) (ComposableArrows.mk₀ s)
  have hS : (Splitting.srcMap α).app _ S = (fibreBase (forgetOn B P) m).app _ x :=
    Subtype.ext ((eq_ofNerve_mk₀ _).trans hX.symm)
  refine ⟨SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm S) (SSet.yonedaEquiv.symm x)
    (SSet.yonedaEquiv.injective ?_)), ?_⟩
  · refine (SSet.yonedaEquiv_comp _ _).trans ((congrArg _ (Equiv.apply_symm_apply _ S)).trans ?_)
    exact hS.trans ((congrArg _ (Equiv.apply_symm_apply _ x)).symm.trans
      (SSet.yonedaEquiv_comp _ _).symm)
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ x))

/-- The edge of an exhaustive morphism has an exhaustive morphism. -/
theorem isExhaustive_edgeHom_ofNerve {X Y : SnglrFam} (g : X ⟶ Y) (hg : IsExhaustive g) :
    IsExhaustive (edgeHom
      ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
  have e : edgeHom ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = g :=
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  exact e.symm ▸ hg

variable [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [IsManifoldProperty P] [Quasicategory snglrNerve]

/-- Over the splittings the structures on the sources push to the targets by coCartesian
edges. -/
theorem exists_pushforward (α : Fin n → Option (Fin 1)) :
    ∃ (L : structuredSplitting B P α ⊗ Δ[1] ⟶ mfldTensor B P)
      (v : structuredSplitting B P α ⟶ (fibre (familyProj (forgetOn B P)) (NFin.pt 1) : SSet.{1})),
      ι₀ ≫ L = structuredSplitting.source B P α ≫
        (fibre (familyProj (forgetOn B P)) (NFin.pt n)).ι ∧
      ι₁ ≫ L = v ≫ (fibre (familyProj (forgetOn B P)) (NFin.pt 1)).ι ∧
      v ≫ fibreBase (forgetOn B P) 1 = structuredSplitting.base B P α ≫ Splitting.outMap α none ∧
      ∀ a, IsCoCartesianEdge (mfldTensor.proj B P) (componentEdge L a) ∧
        (mfldTensor.proj B P).app _ (componentEdge L a) = ComposableArrows.mk₁ (α :
          FinPtd.of.{1} n ⟶ FinPtd.of 1) := by
  have : InnerFibration (forgetOn B P) := (forgetOn_isRightFibration B P).innerFibration
  have : InnerFibration (toFamilies B P) := innerFibration_toBase (forgetOn B P)
  let p := structuredSplitting.base B P α
  let u := structuredSplitting.source B P α
  let w : structuredSplitting B P α ⊗ Δ[1] ⟶ snglrTensorNerve :=
    p ▷ Δ[1] ≫ Splitting.cylinder α
  have hsplit : ∀ b, SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ w) =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((p.app _ b).obj ⟨⟨0⟩⟩).hom) := fun b => by
    rw [show lift (SSet.const b) (𝟙 Δ[1]) ≫ w =
        lift (SSet.const (p.app _ b)) (𝟙 Δ[1]) ≫ Splitting.cylinder α by
      rw [lift_whiskerRight_assoc, SSet.const_comp], component_eq_app_σ]
    refine Eq.trans ?_ (CoherentNerve.transformation_app_edge _ (Splitting.isNatural_hom α)
      (p.app _ b))
    refine congrArg (fun t => (Splitting.cylinder α).app (op ⦋1⦌)
      ((SimplicialNerve (Splitting α)).σ 0 (p.app _ b), t)) ?_
    exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl)))
  have hexh : ∀ b : (structuredSplitting B P α) _⦋0⦌,
      IsExhaustive ((p.app _ b).obj ⟨⟨0⟩⟩).hom := fun b ⟨j, y⟩ => by
    obtain ⟨i, h, x, hx⟩ := ((p.app _ b).obj ⟨⟨0⟩⟩).exists_eq j y
    exact ⟨⟨i, x⟩, h, hx⟩
  have hlift : ∀ b : (structuredSplitting B P α) _⦋0⦌,
      b ∉ (⊥ : (structuredSplitting B P α).Subcomplex).obj (op ⦋0⦌) →
        ∃ e : (mfldTensor B P) _⦋1⦌,
          (mfldTensor B P).δ 1 e = (u ≫ (fibre (familyProj (forgetOn B P)) (NFin.pt n)).ι).app _ b ∧
          (toFamilies B P).app _ e = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ w) ∧
            IsCoCartesianEdge (toFamilies B P) e := fun b _ => by
    have he : IsExhaustiveEdge (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ w)) := by
      rw [hsplit]
      exact isExhaustiveEdge_of_isExhaustive (isExhaustive_edgeHom_ofNerve _ (hexh b))
    obtain ⟨e, h₁, h₂⟩ := exists_lift_of_isExhaustiveEdge
      ((u ≫ (fibre (familyProj (forgetOn B P)) (NFin.pt n)).ι).app _ b) _ he (by
      rw [hsplit]
      refine (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 1 _).symm.trans ?_
      refine (congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl :
          (nerve SnglrFam).δ (1 : Fin 2) (ComposableArrows.mk₁ ((p.app _ b).obj ⟨⟨0⟩⟩).hom) =
            ComposableArrows.mk₀ ((p.app _ b).obj ⟨⟨0⟩⟩).srcFam)).trans ?_
      have hp := structuredSplitting.srcMap_base b
      exact (eq_ofNerve_mk₀ ((CoherentNerve.mapOfEnriched (Splitting.srcFunctor α)).app (op ⦋0⦌)
        (p.app _ b))).symm.trans (congrArg Subtype.val hp))
    exact ⟨e, h₁, h₂, isCoCartesianEdge_toFamilies e (h₂.symm ▸ he)⟩
  obtain ⟨L, -, hL₀, hLw, hLc⟩ := exists_coCartesian_homotopy_extension (p := toFamilies B P)
    (⊥ : (structuredSplitting B P α).Subcomplex)
    ((⊥ : (structuredSplitting B P α).Subcomplex).ι ▷ Δ[1] ≫ fst _ _ ≫ u ≫
      (fibre (familyProj (forgetOn B P)) (NFin.pt n)).ι)
    (u ≫ (fibre (familyProj (forgetOn B P)) (NFin.pt n)).ι) w
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => z.1.2.elim)
    (by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((ι₀_comp_assoc _ _).trans
        (congrArg (p ≫ ·) (Splitting.ι₀_comp_cylinder α))).symm)
      exact (congrArg (· ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} n)).ι)
        pullback.condition).symm)
    (fun k => k.2.elim) hlift
  have hL₁ : (ι₁ ≫ L) ≫ toFamilies B P =
      p ≫ CoherentNerve.mapOfEnriched (Splitting.tgtFunctor α) :=
    (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hLw).trans ((ι₁_comp_assoc _ _).trans
      (congrArg (p ≫ ·) (Splitting.ι₁_comp_cylinder α))))
  have hv : Subcomplex.range (ι₁ ≫ L) ≤ fibre (familyProj (forgetOn B P)) (NFin.pt 1) := by
    rintro m - ⟨σ, rfl⟩
    exact (congrArg (fun z => snglrTensorNerve.proj.app m z ∈
      (SSet.Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj m)
        (ConcreteCategory.congr_hom (congr_app hL₁ m) σ)).mpr
          (mem_of_isOverPt (Splitting.isOverPt_tgtFunctor (p.app m σ)))
  refine ⟨L, Subcomplex.lift (ι₁ ≫ L) hv, hL₀, (Subcomplex.lift_ι _ _).symm, ?_, fun a => ?_⟩
  · refine (cancel_mono (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι).1 ?_
    exact (congrArg (· ≫ toFamilies B P) (Subcomplex.lift_ι _ hv)).trans hL₁
  · have hb : (toFamilies B P).app _ (componentEdge L a) =
        (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((p.app _ a).obj ⟨⟨0⟩⟩).hom) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hLw, hsplit]
    refine ⟨isCoCartesianEdge_of_isExhaustive _ ?_, ?_⟩
    · rw [show (componentEdge L a).base = _ from hb]
      exact isExhaustive_edgeHom_ofNerve _ (hexh a)
    · refine (congrArg (snglrTensorNerve.proj.app _) hb).trans
        ((CoherentNerve.toNerveApp_ofNerve_mk₁ _ _).trans ?_)
      exact congrArg ComposableArrows.mk₁ ((p.app _ a).obj ⟨⟨0⟩⟩).index_hom

variable (B P)

/-- **Maps onto one index lift with cofinal cylinders**: every map to `⟨1⟩` has at every family
of `B`-manifolds a coCartesian lift with a cofinal cylinder of disks. -/
theorem exists_lift_hasCofinalCylinder (x : (mfldTensor B P) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = (mfldTensor.proj B P).app _ x) (hf₀ : NFin.δ 0 f = NFin.pt 1) :
    ∃ e : (mfldTensor B P) _⦋1⦌, (mfldTensor B P).δ 1 e = x ∧ (mfldTensor.proj B P).app _ e = f ∧
      IsCoCartesianEdge (mfldTensor.proj B P) e ∧
      HasCofinalCylinder (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) e := by
  let π := familyProj (forgetOn B P)
  let Q : (mfldTensor B P) _⦋0⦌ → Prop := fun v => v ∈ diskFamilies B P
  obtain ⟨X, hX⟩ := exists_eq_famVertex x.base
  have hx : π.app _ x = NFin.pt X.card :=
    (congrArg (snglrTensorNerve.proj.app _) hX).trans (ComposableArrows.ext₀ rfl)
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f (hf.trans hx)
  obtain rfl : l = 1 := congrArg (fun o : NFin.{1} _⦋0⦌ => (o.obj 0).down) hf₀
  obtain ⟨a, ha⟩ := exists_structuredSplitting α ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  obtain ⟨L, v, hL₀, hL₁, hv, hL⟩ := exists_pushforward (B := B) (P := P) α
  let A := structuredSplitting B P α
  let u := structuredSplitting.source B P α
  have hval₀ : ∀ {m : SimplexCategory} (z : A.obj (op m)),
      DiskKanExtension.value L z (SimplexCategory.const m ⦋1⦌ 0) = (u.app _ z).1 := fun z =>
    ConcreteCategory.congr_hom (congr_app hL₀ _) z
  have hval₁ : ∀ {m : SimplexCategory} (z : A.obj (op m)),
      DiskKanExtension.value L z (SimplexCategory.const m ⦋1⦌ 1) = (v.app _ z).1 := fun z =>
    ConcreteCategory.congr_hom (congr_app hL₁ _) z
  refine ⟨componentEdge L a, ?_, (hL a).2, (hL a).1, ?_⟩
  · refine Eq.trans (congrArg (fun k => (mfldTensor B P).map (Quiver.Hom.op k) _)
      SimplexCategory.δ_one_eq_const) ?_
    exact (map_componentEdge L a 0).trans ((hval₀ a).trans (congrArg Subtype.val ha))
  -- the coordinates
  let I := Option {i : Fin X.card // α i = none}
  let U : SSet.{1} := fibre π (NFin.pt 1)
  let W : SSet.{1} := fibre snglrTensorNerve.proj (NFin.pt.{1} 1)
  let Φ : I → (A ⟶ U) := fun b => b.elim v fun i => u ≫ familyMember (forgetOn B P) X.card i.1
  have hΦ : ∀ b, Φ b ≫ fibreBase (forgetOn B P) 1 =
      structuredSplitting.base B P α ≫ Splitting.outMap α b := by
    rintro (_ | i)
    · exact hv
    · show (u ≫ familyMember (forgetOn B P) X.card i.1) ≫ _ = _
      rw [Category.assoc, ← fibreBase_comp_memberFunctor, Splitting.outMap_some,
        ← Category.assoc, ← Category.assoc, pullback.condition]
  let Ψ : A ⟶ ∏ᶜ fun _ : I => U := Pi.lift Φ
  let G : (∏ᶜ fun _ : I => U) ⟶ ∏ᶜ fun _ : I => W :=
    Limits.Pi.map fun _ => fibreBase (forgetOn B P) 1
  have hG : SSet.IsRightFibration_o G := SSet.IsRightFibration_o.piMap fun _ =>
    fibreBase_isRightFibration _ (forgetOn_isRightFibration B P)
  have hΨG : Ψ ≫ G = structuredSplitting.base B P α ≫ Pi.lift (Splitting.outMap α) :=
    Pi.hom_ext _ _ fun b => by
      simp only [Ψ, G, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, hΦ]
      exact congrArg (structuredSplitting.base B P α ≫ ·) (Pi.lift_π (Splitting.outMap α) b).symm
  have hΨGf : SSet.IsRightFibration_o (Ψ ≫ G) :=
    hΨG ▸ structuredSplitting.isRightFibration_base.comp
      Splitting.isRightFibration_pi_lift_outMap
  -- the disks
  let D₁ : U.Subcomplex := ((mfldTensor B P).fullSubcomplex_o Q).preimage (fibre π (NFin.pt 1)).ι
  let Dₙ : (fibre π (NFin.pt X.card) : SSet.{1}).Subcomplex :=
    ((mfldTensor B P).fullSubcomplex_o Q).preimage (fibre π (NFin.pt X.card)).ι
  let T : (∏ᶜ fun _ : I => W).Subcomplex :=
    (∏ᶜ fun _ : I => W).fullSubcomplex_o fun w =>
      ∀ b, IsDiskBase B P ((Pi.π (fun _ : I => W) b).app _ w)
  have hπG : ∀ (z : (∏ᶜ fun _ : I => U : SSet.{1}) _⦋0⦌) b,
      (Pi.π (fun _ : I => W) b).app _ (G.app _ z) =
        (fibreBase (forgetOn B P) 1).app _ ((Pi.π (fun _ : I => U) b).app _ z) := fun z b =>
    ConcreteCategory.congr_hom
      (congr_app (Limits.Pi.map_π (fun _ => fibreBase (forgetOn B P) 1) b) _) z
  have hΦv : ∀ {m : SimplexCategoryᵒᵖ} (z : A.obj m) b,
      (Pi.π (fun _ : I => U) b).app _ (Ψ.app _ z) = (Φ b).app _ z := fun z b =>
    ConcreteCategory.congr_hom (congr_app (Pi.lift_π Φ b) _) z
  have hC : Dₙ.preimage u = T.preimage (Ψ ≫ G) := by
    refine (congrArg (fun D => Subcomplex.preimage D u)
      (SSet.preimage_fullSubcomplex (fibre π (NFin.pt X.card)).ι Q)).trans
      ((SSet.preimage_fullSubcomplex u _).trans (Eq.trans ?_
        (SSet.preimage_fullSubcomplex (Ψ ≫ G) _).symm))
    refine congrArg _ (funext fun z => propext ?_)
    have hout : ∀ b, (Pi.π (fun _ : I => W) b).app _ ((Ψ ≫ G).app _ z) =
        (Splitting.outMap α b).app _ ((structuredSplitting.base B P α).app _ z) := fun b =>
      (hπG _ b).trans ((congrArg _ (hΦv z b)).trans
        (ConcreteCategory.congr_hom (congr_app (hΦ b) _) z))
    refine Iff.trans ?_ (forall_congr' fun b => by rw [hout b])
    refine (forall_isDiskBase_outMap_iff _ (u.app _ z) ?_ (v.app _ z) ?_).symm
    · exact (structuredSplitting.srcMap_base z).symm
    · exact ConcreteCategory.congr_hom (congr_app hv _) z
  have hD : ∀ {m : SimplexCategoryᵒᵖ} (σ : (∏ᶜ fun _ : I => U : SSet.{1}).obj m),
      σ ∈ (T.preimage G).obj m ↔ ∀ b, (Pi.π (fun _ : I => U) b).app m σ ∈ D₁.obj m := fun σ => by
    simp only [T, D₁, SSet.preimage_fullSubcomplex]
    refine Iff.trans (forall_congr' fun i => forall_congr' fun b => ?_) forall_comm
    refine (iff_of_eq (congrArg (IsDiskBase B P) (hπG _ b))).trans
      ((mem_diskFamilies_iff_isDiskBase _).symm.trans (iff_of_eq (congrArg Q ?_)))
    exact congrArg Subtype.val (NatTrans.naturality_apply (Pi.π (fun _ : I => U) b) _ σ)
  -- the simplices ending at the splitting
  let C : A.Subcomplex := Dₙ.preimage u
  let K : (SSet.overVertex a).Subcomplex := C.preimage (SSet.overVertex.forget a)
  have hrange : ∀ {S : SSet.{1}} (F : A ⟶ S) (D : S.Subcomplex), C = D.preimage F →
      Subcomplex.range (K.ι ≫ SSet.overVertex.mapTo F a) ≤
        D.preimage (SSet.overVertex.forget (F.app _ a)) := by
    rintro S F D hF m - ⟨σ, rfl⟩
    have h : ((SSet.overVertex.forget a).app m σ.1) ∈ (D.preimage F).obj m := hF ▸ σ.2
    exact (congrArg (· ∈ D.obj m) (ConcreteCategory.congr_hom
      (congr_app (SSet.overVertex.mapTo_forget F a) m) σ.1)).mpr h
  let ru := Subcomplex.lift (K.ι ≫ SSet.overVertex.mapTo u a) (hrange u Dₙ rfl)
  let φ := Subcomplex.lift (K.ι ≫ SSet.overVertex.mapTo Ψ a)
    (hrange Ψ (T.preimage G) (hC.trans (Subcomplex.preimage_comp _ _ _)))
  -- cofinality at the source
  have hru : SSet.IsCofinal ru := SSet.isCofinal_of_trivialFibrations_comp (g := 𝟙 _)
    (by
      rw [Category.comp_id]
      exact SSet.trivialFibrations_mapTo_preimage
        structuredSplitting.isRightFibration_source a Dₙ rfl _)
    fun _ _ j _ => inferInstance
  have hP := exists_coCartesian_lift_diskFamilies B P
  have hπ := isCoCartesianFibration_mfldTensor B P
  -- cofinality at the target
  let g := Subcomplex.lift (((T.preimage G).preimage (SSet.overVertex.forget (Ψ.app _ a))).ι ≫
    SSet.overVertex.mapTo G (Ψ.app _ a)) (show _ ≤ T.preimage (SSet.overVertex.forget _) by
      rintro m - ⟨σ, rfl⟩
      exact (congrArg (· ∈ T.obj m) (ConcreteCategory.congr_hom
        (congr_app (SSet.overVertex.mapTo_forget G (Ψ.app _ a)) m) σ.1)).mpr σ.2)
  have hφ : SSet.IsCofinal φ := by
    refine SSet.isCofinal_of_trivialFibrations_comp (g := g) ?_
      (SSet.trivialFibrations_mapTo_preimage hG _ T rfl _)
    have e : φ ≫ g = Subcomplex.lift (K.ι ≫ SSet.overVertex.mapTo (Ψ ≫ G) a)
        (hrange (Ψ ≫ G) T hC) := (cancel_mono (Subcomplex.ι _)).1 rfl
    rw [e]
    exact SSet.trivialFibrations_mapTo_preimage hΨGf a T hC _
  let q := sliceProj (fun b => Pi.π (fun _ : I => U) b) (Ψ.app _ a) (T.preimage G)
    (fun _ => D₁) hD
  have : Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) := by
    have : Quasicategory snglrTensorNerve :=
      inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
    have : InnerFibration snglrTensorNerve.proj :=
      innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
    exact quasicategory_fibre _ _
  have hcontr : ∀ M : U _⦋0⦌, SSet.IsCofinal
      (SSet.toPt_o (D₁.preimage (SSet.overVertex.forget M) : SSet.{1})) := by
    have e : D₁ = diskPart B P := congrArg (fun D => Subcomplex.preimage D (fibre π (NFin.pt 1)).ι)
      (fullSubcomplex_mem_diskFamilies B P)
    intro M
    rw [e]
    exact (isSmallContractibleShape_memberDiskSlice (forgetOn_isRightFibration B P) M).2
  have hq : SSet.IsCofinal (q none) := by
    have : IsIso (Pi.lift fun b => Pi.π (fun _ : I => U) b) := by
      rw [show (Pi.lift fun b => Pi.π (fun _ : I => U) b) = 𝟙 _ from
        Pi.hom_ext _ _ fun b => by simp]
      infer_instance
    have := isIso_pi_lift_sliceProj (fun b => Pi.π (fun _ : I => U) b) (Ψ.app _ a) (T.preimage G)
      (fun _ => D₁) hD
    rw [← Pi.lift_π q none]
    refine (SSet.isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)).comp
      (SSet.IsCofinal.piProjection _ none fun b _ => ?_)
    exact hcontr _
  refine hasCofinalCylinder_of_homotopy L (fun z => (hL z).1) a (hval₀ a)
    ((hval₁ a).trans (congrArg Subtype.val (hΦv a none).symm)) (K := K) K.ι
    (ru ≫ fibreSliceIncl π Q (u.app _ a))
    (φ ≫ q none ≫ fibreSliceIncl π Q ((Pi.π (fun _ : I => U) none).app _ (Ψ.app _ a)))
    (fun m σ => (hval₀ σ.1.1).symm)
    (fun m σ => (congrArg Subtype.val (hΦv σ.1.1 none)).trans (hval₁ σ.1.1).symm)
    (hru.comp (isCofinal_fibreSliceIncl hπ hP _))
    (hφ.comp (hq.comp (isCofinal_fibreSliceIncl hπ hP _)))

end BManifold
