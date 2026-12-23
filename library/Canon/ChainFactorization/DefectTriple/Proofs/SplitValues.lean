/-
Values of simplicial objects of sections sending given edges to coCartesian edges.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.FibreTransport
import Canon.ChainFactorization.DefectTriple.Proofs.FunTensorDetection
import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Values of simplicial objects of sections sending given edges to coCartesian edges

Let `q` be a coCartesian fibration over pointed finite sets.  For sections of `q` over `u` that
send given edges to coCartesian edges, the value at the target of such an edge is, up to natural
equivalence, an associated functor after the value at the source, and by the Segal condition the
value at a family is detected by the values at its members.  So the values of a simplicial object
of sections are split as soon as those at enough objects are.  Symmetric monoidal functors and
functors symmetric monoidal in each of two variables are examples.

## Main results

* `FieldTheoryResults.DefectTriple.areNaturallyEquivalent_sectionValue`
* `FieldTheoryResults.DefectTriple.isSplit_sectionValue_target`
* `FieldTheoryResults.DefectTriple.isSplit_sectionValue_of_segal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {C V : SSet.{u}} {p : C ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

variable (p q) in
/-- The value of symmetric monoidal functors at a vertex, in its fibre. -/
abbrev valueAt (c : C _⦋0⦌) :
    (FunTensor p q : SSet.{u}) ⟶ (fibre q (p.app _ c) : SSet.{u}) :=
  fullSectionsValue q p {x | IsSymMonFunctor p q ((homVertexEquiv C V).symm x)} c

/-- The value at a vertex is the evaluation at it. -/
theorem valueAt_ι (c : C _⦋0⦌) :
    valueAt p q c ≫ (fibre q (p.app _ c)).ι = lift (SSet.const c) (𝟙 _) ≫ evalFun p q := by
  ext d z
  rfl

/-- Symmetric monoidal functors send coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_funTensor (x : (FunTensor p q : SSet.{u}) _⦋0⦌) (e : C _⦋1⦌)
    (he : e ∈ {e | IsCoCartesianEdge p e}) :
    IsCoCartesianEdge q (((homVertexEquiv C V).symm x.1).app _ e) :=
  ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).2 e he

variable {P : Set (((ihom C).obj V) _⦋0⦌)} {E : Set (C _⦋1⦌)}
  (hval : ∀ (x : (fullSections q p P : SSet.{u}) _⦋0⦌), ∀ e ∈ E,
    IsCoCartesianEdge q (((homVertexEquiv C V).symm x.1).app _ e))

/-- The value at a vertex of a section is the evaluation at it. -/
theorem fullSectionsValue_ι (c : C _⦋0⦌) :
    fullSectionsValue q p P c ≫ (fibre q (p.app _ c)).ι =
      lift (SSet.const c) (𝟙 _) ≫ MonoidalClosed.uncurry (fullSections q p P).ι := by
  ext d z
  rfl

include hval

/-- **The value at the target of a given edge** is, up to natural equivalence, an associated
functor after the value at the source. -/
theorem areNaturallyEquivalent_sectionValue (hq : IsCoCartesianFibration q) {c c' : C _⦋0⦌}
    (φ : Edge c c') (hφ : φ.edge ∈ E)
    {F : (fibre q (p.app _ c) : SSet.{u}) ⟶ fibre q (p.app _ c')}
    (hF : IsAssociatedFunctor q (φ.map p) F) :
    AreNaturallyEquivalent (fullSectionsValue q p P c ≫ F) (fullSectionsValue q p P c') := by
  let X : SSet.{u} := fullSections q p P
  let inc : X ⟶ (sections q p : SSet.{u}) := Subcomplex.homOfLE inf_le_left
  let U : C ⊗ X ⟶ V := MonoidalClosed.uncurry (fullSections q p P).ι
  have hU : U ≫ q = fst _ _ ≫ p := uncurry_sections_comp inc
  let G : X ⊗ Δ[1] ⟶ V := lift (snd _ _ ≫ SSet.yonedaEquiv.symm φ.edge) (fst _ _) ≫ U
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := id hF
  have hG₀ : ι₀ ≫ G = fullSectionsValue q p P c ≫ (fibre q _).ι := by
    rw [fullSectionsValue_ι, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp,
      yonedaEquiv_symm_app_zero, φ.src_eq]
  have hG₁ : ι₁ ≫ G = fullSectionsValue q p P c' ≫ (fibre q _).ι := by
    rw [fullSectionsValue_ι, comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp,
      yonedaEquiv_symm_app_one, φ.tgt_eq]
  have : InnerFibration q := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  refine AreNaturallyEquivalent.symm ?_
  refine hq.areNaturallyEquivalent_of_transformations (φ.map p).tgt_eq
    (G := G) (G' := fullSectionsValue q p P c ▷ Δ[1] ≫ θ) ⟨?_, fun v => ?_⟩ ⟨?_, fun v => ?_⟩ ?_
    hG₁ ?_
  · exact (Category.assoc _ _ q).trans
      ((congrArg (lift _ _ ≫ ·) hU).trans
        ((lift_fst_assoc _ _ p).trans ((Category.assoc _ _ _).trans
          (congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv_symm_comp φ.edge p)))))
  · refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hval v φ.edge hφ)
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (congrArg (fun ψ : C ⟶ V => ψ.app _ φ.edge)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (fullSections q p P).ι v)).symm
    exact congrArg (U.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply φ.edge)
      (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => X.map r.op v) (Subsingleton.elim _ _)))
  · exact (Category.assoc _ θ q).trans
      ((congrArg (_ ▷ Δ[1] ≫ ·) hθ.1).trans (whiskerRight_snd_assoc _ _ _))
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hθ.2 _
  · rw [hG₀, ι₀_comp_assoc, hθ₀]
  · rw [ι₁_comp_assoc, hθ₁]
    exact (Category.assoc _ _ _).symm

variable {U : SimplicialObjectIn (fullSections q p P : SSet.{u})}

/-- **A simplicial object of sections split at the source of a given edge is split at its
target.** -/
theorem isSplit_sectionValue_target (hq : IsCoCartesianFibration q) {c c' : C _⦋0⦌}
    (φ : Edge c c') (hφ : φ.edge ∈ E)
    (h : IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c)) :
    IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c') := by
  have : InnerFibration q := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor (φ.map p)
  obtain ⟨W, hW⟩ := h
  refine IsSplitSimplicialObject.of_areNaturallyEquivalent
    (U := U ≫ fullSectionsValue q p P c ≫ F) ⟨W ≫ F, ?_⟩
    ((AreNaturallyEquivalent.symm
      (areNaturallyEquivalent_sectionValue hval hq φ hφ hF)).comp_left U)
  exact (Category.assoc _ W F).symm.trans ((congrArg (· ≫ F) hW).trans (Category.assoc _ _ _))

/-- **A simplicial object of sections split at the members of a family is split at the
family.** -/
theorem isSplit_sectionValue_of_segal [IsSymmetricMonoidal q] {m : ℕ} {c : C _⦋0⦌}
    (hc : p.app _ c = NFin.pt m) {a : Fin m → C _⦋0⦌} (φ : ∀ i, Edge c (a i))
    (hφ : ∀ i, (φ i).edge ∈ E) (hρ : ∀ i, p.app _ (φ i).edge = (NFin.rho m i).edge)
    (h : ∀ i, IsSplitSimplicialObject (U ≫ fullSectionsValue q p P (a i))) :
    IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c) := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have : InnerFibration q := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨F, hF, hE⟩ := IsSymmetricMonoidal.segal (p := q) m
  have ha : ∀ i, p.app _ (a i) = NFin.pt 1 := fun i => by
    rw [← (φ i).tgt_eq, δ_naturality_apply, hρ i, (NFin.rho m i).tgt_eq]
  have key : ∀ {s : NFin.{u} _⦋0⦌} (hs : p.app _ c = s) {t : Fin m → NFin.{u} _⦋0⦌}
      (_ : ∀ i, p.app _ (a i) = t i) (ε : ∀ i, Edge s (t i))
      (_ : ∀ i, (ε i).edge = p.app _ (φ i).edge)
      (T : ∀ i, (fibre q s : SSet.{u}) ⟶ fibre q (t i))
      (_ : ∀ i, IsAssociatedFunctor q (ε i) (T i)) (_ : IsEquivalence (Pi.lift T)),
      IsSplitSimplicialObject (U ≫ fullSectionsValue q p P c) := by
    rintro _ rfl t ht ε hε T hT ⟨-, -, G, hG, -⟩
    obtain rfl : t = fun i => p.app _ (a i) := funext fun i => (ht i).symm
    let v := fun b => fullSectionsValue q p P b
    have e : ∀ i, AreNaturallyEquivalent (v c ≫ T i) (v (a i)) := fun i =>
      areNaturallyEquivalent_sectionValue hval hq (φ i) (hφ i)
        ((show ε i = (φ i).map p from Edge.ext (hε i)) ▸ hT i)
    choose W hW using h
    have hsplit : IsSplitSimplicialObject (U ≫ v c ≫ Pi.lift T ≫ G) := by
      refine IsSplitSimplicialObject.of_areNaturallyEquivalent
        (U := Pi.lift (fun i => U ≫ v (a i)) ≫ G) ⟨Pi.lift W ≫ G, ?_⟩ ?_
      · exact (Category.assoc _ _ G).symm.trans (congrArg (· ≫ G) (Pi.hom_ext _ _ fun i =>
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π W i))).trans
            ((hW i).trans (Pi.lift_π (fun j => U ≫ v (a j)) i).symm)))
      · rw [show U ≫ v c ≫ Pi.lift T ≫ G = Pi.lift (fun i => U ≫ v c ≫ T i) ≫ G from by
          simp only [← Category.assoc]
          exact congrArg (· ≫ G) (Pi.hom_ext _ _ fun i => by simp)]
        exact (AreNaturallyEquivalent.pi_lift fun i => (e i).comp_left U).comp_right G
    refine hsplit.of_areNaturallyEquivalent ?_
    simpa only [Category.assoc, Category.comp_id] using (hG.comp_left (U ≫ v c))
  exact key hc ha (fun i => NFin.rho m i) (fun i => (hρ i).symm) F hF hE

end FieldTheoryResults.DefectTriple
