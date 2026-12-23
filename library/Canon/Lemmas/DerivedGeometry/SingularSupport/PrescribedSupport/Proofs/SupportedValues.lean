import Canon.Bridge.Proofs.DerivedGeometry.ModuleShift
import Canon.Lemmas.DerivedGeometry.DGModule.ConeFactor
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Proofs.SupportedClasses

/-!
# The coherent modules with prescribed singular support form a triangulated subcategory

Let `j` be a fully faithful map of the coherent modules into a quasicategory with triangulated
homotopy category whose images form a triangulated subcategory, and let an exact functor back to
all modules extend the inclusion.  The images of the coherent modules with singular support in a
conic closed `N` form a triangulated subcategory: shifts of images are images of shifts, and a
cone of a map of images is killed by the powers that kill the cone of a chain map and the shifted
source.

## Main results

* `DerivedGeometry.supportedValues`: the subcategory.
* `DerivedGeometry.isTriangulated_supportedValues`.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

open DGModule (homClass homCycleOfHom homCycles homComp homId homHomology)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {C : SSet.{u + 1}} (j : coherentModules R ⟶ C)

/-- The images of coherent modules. -/
def valueObjects : ObjectProperty (hoFunctor.obj C) :=
  fun X => ∃ x, Nonempty ((hoObj (j.app _ x) : hoFunctor.obj C) ≅ X)

/-- The images of coherent modules with singular support in `N`. -/
def supportedValues (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) :
    ObjectProperty (hoFunctor.obj C) :=
  fun X => ∃ (P : SemifreeModule R.1.obj) (hP : P.toDGModule.IsCoherent),
    DG.mapSupport P ⊆ N ∧
      Nonempty ((hoObj (j.app _ (coherentVertex P hP)) : hoFunctor.obj C) ≅ X)

omit [CharZero k] in
/-- Isomorphic modules have the same singular support. -/
theorem mapSupport_eq_of_iso [Algebra ℚ k] {P Q : SemifreeModule R.1.obj}
    (e : hoObj (moduleObject R P) ≅ hoObj (moduleObject R Q)) :
    DG.mapSupport P = DG.mapSupport Q := by
  obtain ⟨c, hc⟩ := exists_homMk_chainMapEdge e.hom
  obtain ⟨d, hd⟩ := exists_homMk_chainMapEdge e.inv
  have hid : ∀ {S : SemifreeModule R.1.obj} {a : homCycles S.toDGModule S.toDGModule 0},
      HomotopyCategory.homMk (chainMapEdge (R := R) a).toTruncated = 𝟙 _ →
        homClass a = homId S.toDGModule := fun h =>
    (homMk_chainMapEdge_eq_iff.1 (h.trans homMk_chainMapEdge_id.symm)).trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))
  refine Set.Subset.antisymm
    (DG.mapSupport_subset_of_retract (add_zero (0 : ℤ)) (homClass c) (homClass d) ?_)
    (DG.mapSupport_subset_of_retract (add_zero (0 : ℤ)) (homClass d) (homClass c) ?_)
  · exact (DGModule.homComp_homClass _ _ _).trans (hid ((homMk_chainMapEdge_comp c d).symm.trans
      ((congrArg₂ (· ≫ ·) hc hd).trans e.hom_inv_id)))
  · exact (DGModule.homComp_homClass _ _ _).trans (hid ((homMk_chainMapEdge_comp d c).symm.trans
      ((congrArg₂ (· ≫ ·) hd hc).trans e.inv_hom_id)))

variable {j} {N : Set (PrimeSpectrum (DG.SingularityRing R.1))}

instance : (valueObjects j).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨x, ⟨a⟩⟩ => ⟨x, ⟨a ≪≫ e⟩⟩

instance : (supportedValues j N).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨P, hP, h, ⟨a⟩⟩ => ⟨P, hP, h, ⟨a ≪≫ e⟩⟩

variable [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})]
  (hff : SSet.Quasicategory.IsFullyFaithful j) {Ψ : C ⟶ moduleCategory R}
  (hψ : AreNaturallyEquivalent (j ≫ Ψ) (coherentModulesIncl R))
  [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [HasZeroObject (hoFunctor.obj C)] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive]
  [Pretriangulated (hoFunctor.obj C)]
  [(valueObjects j).IsTriangulated]
  [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
  (φ : SuspensionIso (moduleCategory R) (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
  [(hoFunctor.map Ψ).toFunctor.CommShift ℤ]

include hψ φ

omit [Quasicategory C] [Quasicategory (coherentModules R : SSet.{u + 1})] in
/-- The shift by `1` or `-1` of a supported image is one. -/
theorem supportedValues_shift {n : ℤ} (hn : n = 1 ∨ n = -1) {X : hoFunctor.obj C}
    (hX : supportedValues j N X) : supportedValues j N (X⟦n⟧) := by
  obtain ⟨P, hP, hsub, ⟨a⟩⟩ := hX
  obtain ⟨w, ⟨b⟩⟩ : valueObjects j (X⟦n⟧) :=
    (valueObjects j).le_shift n _ ⟨coherentVertex P hP, ⟨a⟩⟩
  obtain ⟨W, hW, rfl⟩ := exists_eq_coherentVertex w
  obtain ⟨γ, -⟩ := exists_valueIso hψ
  let T := (hoFunctor.map Ψ).toFunctor
  obtain ⟨e⟩ : Nonempty ((hoObj (moduleObject R P) : hoFunctor.obj (moduleCategory R))⟦n⟧ ≅
      hoObj (moduleObject R (P.shift n))) := by
    rcases hn with rfl | rfl
    exacts [nonempty_shift_one_iso φ P, nonempty_shift_neg_one_iso φ P]
  let i : (hoObj (moduleObject R W) : hoFunctor.obj (moduleCategory R)) ≅
      hoObj (moduleObject R (P.shift n)) :=
    (γ (coherentVertex W hW)).symm ≪≫ T.mapIso b ≪≫ (T.commShiftIso n).app X ≪≫
      (shiftFunctor _ n).mapIso (T.mapIso a.symm ≪≫ γ (coherentVertex P hP)) ≪≫ e
  refine ⟨W, hW, ?_, ⟨b⟩⟩
  rw [mapSupport_eq_of_iso i]
  exact (DG.mapSupport_shift_subset n).trans hsub

variable [IsNoetherianRing (CommDGAlgCat.zeroHomology R.1)]

include hff

/-- A cone of a map between supported images is a supported image. -/
theorem supportedValues_cone (hN : DG.IsConicClosed N) (T : Triangle (hoFunctor.obj C))
    (hT : T ∈ distTriang _) (h₁ : supportedValues j N T.obj₁) (h₂ : supportedValues j N T.obj₂) :
    supportedValues j N T.obj₃ := by
  obtain ⟨S, hS, hSN, ⟨s⟩⟩ := supportedValues_shift hψ φ (Or.inl rfl) h₁
  obtain ⟨P, hP, hPN, ⟨a⟩⟩ := h₁
  obtain ⟨Q, hQ, hQN, ⟨b⟩⟩ := h₂
  obtain ⟨w, ⟨ι⟩⟩ : valueObjects j T.obj₃ :=
    (valueObjects j).ext_of_isTriangulatedClosed₃ T hT ⟨_, ⟨a⟩⟩ ⟨_, ⟨b⟩⟩
  obtain ⟨W, hW, rfl⟩ := exists_eq_coherentVertex w
  -- a chain map with its cone
  obtain ⟨c, hc⟩ := exists_valueClass_eq j hP hQ hff (a.hom ≫ T.mor₁ ≫ b.inv)
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  let K := SemifreeModule.cone f
  have hK : K.toDGModule.IsCoherent := SemifreeModule.isCoherent_cone f hP hQ
  let v := valueClass j hQ hK (homCycleOfHom (SemifreeModule.coneIncl f))
  have hv : T.mor₁ ≫ b.inv ≫ v = 0 := by
    rw [← cancel_epi a.hom, comp_zero, ← Category.assoc, ← Category.assoc]
    refine (congrArg (· ≫ v) ((Category.assoc _ _ _).trans hc.symm)).trans ?_
    refine (valueClass_comp j hP hQ hK _ _).trans ((valueClass_eq_zero_iff hP hK hψ hff).2 ?_)
    exact (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))).trans
      (SemifreeModule.homClass_comp_coneIncl_eq_zero f)
  obtain ⟨φ', hφ'⟩ := Triangle.yoneda_exact₂ T hT (b.inv ≫ v) hv
  obtain ⟨c', hc'⟩ := exists_valueClass_eq j hQ hW hff (b.hom ≫ T.mor₂ ≫ ι.inv)
  obtain ⟨u, rfl⟩ := exists_homCycleOfHom_eq c'
  have hfu : homClass (homCycleOfHom (f ≫ u)) = 0 := by
    refine (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))).trans
      ((valueClass_eq_zero_iff hP hW hψ hff).1
        ((valueClass_comp j hP hQ hW (homCycleOfHom f) (homCycleOfHom u)).symm.trans ?_))
    rw [hc, hc']
    have h := comp_distTriang_mor_zero₁₂ T hT
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h, zero_comp, comp_zero]
  obtain ⟨G, hG⟩ := SemifreeModule.exists_coneIncl_comp_eq f u hfu
  let G' := valueClass j hK hW (homCycleOfHom G)
  have hG' : v ≫ G' = valueClass j hQ hW (homCycleOfHom u) :=
    (valueClass_comp j hQ hK hW _ _).trans ((valueClass_eq_iff hQ hW hψ).2
      (congrArg homClass (Subtype.ext (congrArg (fun h => h.toLinearMap.toAddMonoidHom) hG))))
  -- the identity of the cone is a sum of two maps through supported modules
  obtain ⟨z, hz⟩ := Triangle.yoneda_exact₃ T hT (𝟙 T.obj₃ - φ' ≫ G' ≫ ι.hom) (by
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, ← hφ', Category.assoc,
      ← Category.assoc v, hG', hc', sub_eq_zero]
    simp)
  have hKN : DG.mapSupport K ⊆ N :=
    (DG.mapSupport_cone_subset f).trans (Set.union_subset hQN hPN)
  refine ⟨W, hW, (DG.mapSupport_subset_iff hN hW).2 fun p g₀ hg₀ hgN => ?_, ⟨ι⟩⟩
  obtain ⟨e₁, he₁⟩ := (DG.mapSupport_subset_iff hN hK).1 hKN p g₀ hg₀ hgN
  obtain ⟨e₂, he₂⟩ := (DG.mapSupport_subset_iff hN hS).1 hSN p g₀ hg₀ hgN
  refine ⟨e₁ + e₂, ?_⟩
  have hf := DG.pow_mem_degreePart hg₀ (e₁ + e₂)
  obtain ⟨g, hg⟩ := QuotientAddGroup.mk_surjective
    (supportOperator W ((p * (e₁ + e₂) : ℕ) : ℤ) (g₀ ^ (e₁ + e₂)))
  let o := valueClass j (SemifreeModule.isCoherent_shift hW _) hW g
  have hoK : o ≫ ι.hom ≫ φ' = 0 :=
    valueClass_supportOperator_comp_eq_zero hff hψ hW hK hf
      (by rw [pow_add, mul_comm, mul_smul, he₁, smul_zero]) hg _
  have hoS : o ≫ ι.hom ≫ T.mor₃ ≫ s.inv = 0 :=
    valueClass_supportOperator_comp_eq_zero hff hψ hW hS hf
      (by rw [pow_add, mul_smul, he₂, smul_zero]) hg _
  have ho : o = 0 := by
    have h : o ≫ ι.hom = 0 := by
      have e : 𝟙 T.obj₃ = φ' ≫ G' ≫ ι.hom + (T.mor₃ ≫ s.inv) ≫ s.hom ≫ z := by
        rw [Category.assoc, Iso.inv_hom_id_assoc, ← hz, add_sub_cancel]
      rw [← Category.comp_id (o ≫ ι.hom), e]
      simp only [Preadditive.comp_add, Category.assoc]
      rw [reassoc_of% hoK, reassoc_of% hoS]
      simp
    exact (cancel_mono ι.hom).1 (h.trans zero_comp.symm)
  rw [← DG.homComp_supportOperator_eq_zero_iff hf (homId W.toDGModule),
    DG.homComp_homId_left, ← hg]
  exact (valueClass_eq_zero_iff (SemifreeModule.isCoherent_shift hW _) hW hψ hff).1 ho

/-- **The supported images form a triangulated subcategory.** -/
theorem isTriangulated_supportedValues (hN : DG.IsConicClosed N) :
    (supportedValues j N).IsTriangulated := by
  have h : ∀ (n : ℤ) X, supportedValues j N X → supportedValues j N (X⟦n⟧) := fun n => by
    induction n using Int.induction_on with
    | zero =>
      exact fun X hX =>
        (supportedValues j N).prop_of_iso ((shiftFunctorZero _ ℤ).app X).symm hX
    | succ n ih =>
      exact fun X hX => (supportedValues j N).prop_of_iso
        ((shiftFunctorAdd' _ (n : ℤ) 1 _ rfl).app X).symm
          (supportedValues_shift hψ φ (Or.inl rfl) (ih X hX))
    | pred n ih =>
      exact fun X hX => (supportedValues j N).prop_of_iso
        ((shiftFunctorAdd' _ (-(n : ℤ)) (-1) _ rfl).app X).symm
          (supportedValues_shift hψ φ (Or.inr rfl) (ih X hX))
  have : (supportedValues j N).IsStableUnderShift ℤ := ⟨fun n => ⟨fun X hX => h n X hX⟩⟩
  have : (supportedValues j N).IsTriangulatedClosed₃ :=
    .mk' fun T hT => supportedValues_cone hff hψ φ hN T hT
  have : (supportedValues j N).IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun i : PEmpty.{u + 1} => (i.elim : SemifreeModule R.1.obj)
  have hZ : ∀ x : Z.toDGModule.carrier, x = 0 := fun x =>
    Finsupp.ext fun b => ((b : Σ _ : PEmpty.{u + 1}, _).1).elim
  have hZc : Z.toDGModule.IsCoherent :=
    ⟨⟨0, 0, fun n _ x _ => by rw [hZ x]; exact zero_mem _⟩,
      fun n => ⟨∅, by simp, fun x _ => by rw [hZ x]; exact zero_mem _⟩⟩
  have hid : homId Z.toDGModule = 0 := (congrArg homClass
    (Subtype.ext (AddMonoidHom.ext fun x => (hZ _).trans (hZ _).symm))).trans
      (QuotientAddGroup.mk_zero _)
  refine { exists_zero := ⟨hoObj (j.app _ (coherentVertex Z hZc)), ?_,
    Z, hZc, (DG.mapSupport_subset_iff hN hZc).2 fun _ _ _ _ =>
      ⟨0, by rw [hid, map_zero, smul_zero]⟩, ⟨Iso.refl _⟩⟩ }
  rw [IsZero.iff_id_eq_zero]
  exact (valueClass_id j hZc).symm.trans ((valueClass_eq_zero_iff hZc hZc hψ hff).2
    ((congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x => (hZ _).trans (hZ _).symm))).trans
      (QuotientAddGroup.mk_zero _)))

end DerivedGeometry

end
