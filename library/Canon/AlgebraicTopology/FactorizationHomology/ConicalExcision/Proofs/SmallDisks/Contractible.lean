/-
The disks over a B-manifold form a small weakly contractible shape.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.SmallDisks.Model
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Initial
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Shapes
import Canon.Bridge.Proofs.InfinityCat.SliceStronglyInitial
import Canon.Bridge.Proofs.StratifiedFactorization.EmptyFamily
import Canon.Lemmas.StratifiedFactorization.ManifoldProperty

/-!
# The disks over a B-manifold form a small weakly contractible shape

The empty manifold is a disk for every category of basics and is strongly initial among the
one-member families, so it is a strongly initial object of the disks over a singular manifold,
which are therefore weakly contractible.  With the small right anodyne part this makes the disks
over a `B`-manifold a small weakly contractible shape.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.exists_forget_eq_of_isEmpty`: an empty singular manifold has a structure.
* `BManifold.isDiskBase_emptyVertex`
* `BManifold.isSmallContractibleShape_memberDiskSlice`
-/

open CategoryTheory Simplicial Opposite InfinityCat Topology MorphismProperty
open CartesianMonoidalCategory (fst snd)
open SSet.overVertex (mapTo)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- No basic lies over an empty singular manifold. -/
theorem isEmpty_basicsOver {X : snglrNerve _⦋0⦌} (hX : IsEmpty (snglrNerve.space X).carrier)
    (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((basicsOver (SSet.yonedaEquiv.symm X)).obj d) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨⟨b, a, H⟩, h₀, h₁⟩ :=
    (basicsOver (SSet.yonedaEquiv.symm X)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let e : snglrNerve _⦋1⦌ := H.app (op ⦋1⦌)
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0),
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  obtain ⟨f⟩ := snglrNerve.nonempty_hom e
    (v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (w := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Fin.zero_le _)
  have e₀ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
      bscNerveι.app (op ⦋0⦌) (b.app (op ⦋0⦌) u) := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌)) u)
    refine (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) ?_)
    exact Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp [u]))
      (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
  have e₁ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = X := by
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (congr_app h₁ (op ⦋0⦌)) u).trans ?_)
    · refine (NatTrans.naturality_apply H _ _).symm.trans (congrArg (H.app _) ?_)
      exact Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp [u]))
        (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))
    · refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv X)
      exact congrArg ((SSet.yonedaEquiv.symm X).app (op ⦋0⦌))
        (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
  rw [e₀, e₁] at f
  obtain ⟨φ, -, -⟩ := ((b.app (op ⦋0⦌) u).obj ⟨⟨0⟩⟩).2
  exact hX.elim (f.1 ((fun _ => 0), φ.map (0, OpenCone.apex)))

variable (B) in
/-- An empty singular manifold has a structure for every category of basics. -/
theorem exists_forget_eq_of_isEmpty {X : snglrNerve _⦋0⦌}
    (hX : IsEmpty (snglrNerve.space X).carrier) :
    ∃ M : BManifold B, (BManifold.forget B).app (op ⦋0⦌) M = X := by
  let σ : (Δ[0] : SSet.{1}) ⟶ snglrNerve := SSet.yonedaEquiv.symm X
  let g : basicsOver σ ⟶ B.carrier :=
    { app := fun d => ↾fun s => (isEmpty_basicsOver hX d).elim s
      naturality := fun d _ _ => ConcreteCategory.hom_ext _ _ fun s =>
        (isEmpty_basicsOver hX d).elim s }
  exact ⟨⟨σ, g, NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s =>
    (isEmpty_basicsOver hX d).elim s)⟩, Equiv.apply_symm_apply _ _⟩

/-- The member of the empty family is empty. -/
theorem isEmpty_member_fibreMark_emptyVertex :
    IsEmpty (snglrNerve.space (snglrMarkedNerve.member.app (op ⦋0⦌)
      (fibreMark.app (op ⦋0⦌) emptyVertex))).carrier := by
  let z := (fibreMark.app (op ⦋0⦌) emptyVertex).obj ⟨⟨0⟩⟩
  have h : z.fam = SnglrFam.emptyFam :=
    congrArg (fun y : snglrTensorNerve _⦋0⦌ => y.obj ⟨⟨0⟩⟩) (forget_fibreMark emptyVertex)
  have key : ∀ F : SnglrFam, F = SnglrFam.emptyFam → ∀ i, IsEmpty (F.mem i).space.carrier := by
    rintro _ rfl
    exact SnglrFam.isEmpty_emptyFam
  exact key z.fam h z.idx

variable [IsManifoldProperty P]

variable (B P) in
/-- The empty manifold underlies a disk for every category of basics. -/
theorem isDiskBase_emptyVertex : IsDiskBase B P emptyVertex := by
  let y := snglrMarkedNerve.member.app (op ⦋0⦌) (fibreMark.app (op ⦋0⦌) emptyVertex)
  obtain ⟨M₀, hM₀⟩ : ∃ M : (mfldOn B P) _⦋0⦌, (forgetOn B P).app _ M = y := by
    obtain ⟨M, hM⟩ := exists_forget_eq_of_isEmpty B isEmpty_member_fibreMark_emptyVertex
    have h : IsEmpty M.space.carrier := by
      rw [show M.space = snglrNerve.space y from congrArg snglrNerve.space hM]
      exact isEmpty_member_fibreMark_emptyVertex
    exact ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2
      (IsManifoldProperty.of_secondCountableTopology _)⟩, hM⟩
  let U : SSet.{1} := fibre snglrTensorNerve.proj (NFin.pt.{1} 1)
  let τ₁ : (Δ[0] : SSet.{1}) ⟶ U := SSet.yonedaEquiv.symm emptyVertex
  let τ := τ₁ ≫ (fibre snglrTensorNerve.proj (NFin.pt.{1} 1)).ι
  let W₀ : (Δ[0] : SSet.{1}).Subcomplex := ⊥
  let g : (markedOver snglrMarkedNerve.forget τ : SSet.{1}) ⟶ mfldOn B P :=
    SSet.Subcomplex.ι _ ≫ fst _ _ ≫ SSet.yonedaEquiv.symm M₀
  have hW : SSet.yonedaEquiv.symm M₀ ≫ forgetOn B P =
      τ₁ ≫ fibreMark ≫ snglrMarkedNerve.member := SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hM₀, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl)
  have hg : g ≫ forgetOn B P =
      SSet.Subcomplex.ι _ ≫ fst _ _ ≫ τ₁ ≫ fibreMark ≫ snglrMarkedNerve.member := by
    simp only [g, Category.assoc, hW]
  obtain ⟨x, hx, -⟩ := exists_extension_of_memberValue snglrMarkedNerve.forget
    snglrMarkedNerve.member (forgetOn B P) τ W₀ (SSet.Subcomplex.isInitialBot.to _)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _) g (by
      refine hg.trans (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_)
      exact congrArg (snglrMarkedNerve.member.app m)
        (eq_fibreMark (τ₁.app m w.1.1) w.1.2 w.2).symm) (by
      refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun w => ?_
      exact w.2.2.elim)
  let z := SSet.yonedaEquiv x
  have hz : z.base = emptyVertex.1 :=
    (SSet.yonedaEquiv_comp x _).symm.trans
      ((congrArg SSet.yonedaEquiv hx).trans ((SSet.yonedaEquiv_comp τ₁ _).trans
        (congrArg Subtype.val (Equiv.apply_symm_apply SSet.yonedaEquiv emptyVertex))))
  clear_value z
  have hu : z ∈ (underlying (mfldTensor.proj B P)).obj (op ⦋0⦌) := by
    show snglrTensorNerve.proj.app _ z.base ∈ (SSet.Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj _
    rw [hz]
    exact emptyVertex.2
  refine ⟨⟨z, hu⟩, Subtype.ext hz, ?_⟩
  intro m hm
  let L : BManifold B := (z.lift (𝟙 _) m hm).1
  have hm' : snglrMarkedNerve.forget.app _ m = emptyVertex.1 :=
    hm.trans ((snglrTensorNerve.map_id_apply _ _).trans hz)
  have hL : (BManifold.forget B).app _ L = y :=
    (z.over (𝟙 _) m hm).trans (congrArg _ (eq_fibreMark emptyVertex m hm'))
  have hE : IsEmpty L.space.carrier := by
    rw [show L.space = snglrNerve.space y from congrArg snglrNerve.space hL]
    exact isEmpty_member_fibreMark_emptyVertex
  exact ⟨Empty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, (Set.iUnion_of_empty _).trans (Set.eq_univ_of_forall fun a => hE.elim a)⟩

/-- The disks over a singular manifold have a strongly initial object. -/
theorem exists_isStronglyInitial_baseDiskSlice
    (X : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    ∃ v : (baseDiskSlice B P X : SSet.{1}) _⦋0⦌, IsStronglyInitial v := by
  let U : SSet.{1} := fibre snglrTensorNerve.proj (NFin.pt.{1} 1)
  obtain ⟨S, hS, hS₀⟩ := exists_prepend X
  have hlast : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) := by
    ext i : 3
    fin_cases i
    rfl
  let e : (SSet.overVertex X) _⦋0⦌ :=
    ⟨S, (congrArg (fun φ => U.map (Quiver.Hom.op φ) S) hlast).symm.trans hS⟩
  have he : (SSet.overVertex.forget X).app _ e = emptyVertex :=
    (SSet.overVertex.forget_app_eq_δ e).trans
      (Subtype.ext (SSet.coneSlice.vertex_ext (hS₀.trans obj_emptyVertex.symm)))
  exact ⟨_, IsStronglyInitial.fullSubcomplex_of_prop
    (IsStronglyInitial.overVertex_of_forget e (he ▸ isStronglyInitial_emptyVertex))
    (P := fun v => IsDiskBase B P ((SSet.overVertex.forget X).app _ v))
    ((congrArg (IsDiskBase B P) he).mpr (isDiskBase_emptyVertex B P))⟩

/-- The disks over a singular manifold are weakly contractible. -/
theorem isWeakEquivalence_toPt_baseDiskSlice
    (X : (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1}) _⦋0⦌) :
    Canon.IsWeakEquivalence (SSet.toPt_o (baseDiskSlice B P X : SSet.{1})) := by
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_baseDiskSlice (B := B) (P := P) X
  obtain ⟨c, hc₀, hc₁, -⟩ := hv.exists_contraction_ofSimplex
  refine Canon.IsWeakEquivalence.of_homotopy_inverse (SSet.toPt_o _) (SSet.const v)
    (SSet.Homotopy.ofCylinder c ?_ hc₁) ?_
  · rw [hc₀, SSet.comp_const]
  · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.const v ≫ SSet.toPt_o _) (𝟙 _)]
    exact SSet.Homotopy.constant _

/-- The disks over a `B`-manifold form a weakly contractible shape with a small right anodyne
part. -/
theorem isSmallContractibleShape_memberDiskSlice
    [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})]
    (hf : InfinityCat.IsRightFibration (forgetOn B P))
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    InfinityCat.Rectification.IsSmallContractibleShape (memberDiskSlice M : SSet.{1}) := by
  refine ⟨exists_small_rightAnodyne_memberDiskSlice hf M,
    SSet.isCofinal_toPt_of_isWeakEquivalence ?_⟩
  let p := fibreBase (forgetOn B P) 1
  let T : (SSet.overVertex (p.app _ M)).Subcomplex := baseDiskSlice B P (p.app _ M)
  rw [memberDiskSlice_eq_preimage]
  refine (congrArg (fun f => Canon.IsWeakEquivalence f) (SSet.stdSimplex.isTerminalObj₀.hom_ext
    (SSet.toPt_o _) (T.fromPreimage (mapTo p M) ≫ SSet.toPt_o _))).mpr ?_
  exact (Canon.IsWeakEquivalence.of_rlp (rlp_monomorphisms_fromPreimage_baseDiskSlice hf M)).comp
    (isWeakEquivalence_toPt_baseDiskSlice _)

end BManifold

end
