import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.CubesBoxes
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.InfinityCat.FamilyTransportUnique
import Canon.Lemmas.InfinityCat.SectionKan.Chart
import Canon.Lemmas.SatakeTheory.Tori.Fibres.EquivalenceCancel

/-!
# The comparison with `E_n`-algebras on boxes is unique

An `E_n`-algebra is determined by the algebra over families of boxes that it gives, and equivalences
of such algebras respect the indices of the boxes. So a map to `E_n`-algebras that is compared on
boxes is determined up to natural equivalence.

See more: Lurie, *Higher algebra*, Theorem 5.4.5.9.

## Main results

* `FactorizationHomology.IsComparedOnBoxes.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  TopologicalSpace Opposite InfinityCat

noncomputable section

namespace InfinityCat

/-- Maps into the part of a simplicial subset with given vertices are naturally equivalent if they
are so in the simplicial subset. -/
theorem areNaturallyEquivalent_of_comp_homOfLE {A X : SSet.{u}} {B : X.Subcomplex}
    {P : Set (X _⦋0⦌)} {F G : A ⟶ ((B ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u})}
    (h : AreNaturallyEquivalent (F ≫ Subcomplex.homOfLE inf_le_left)
      (G ≫ Subcomplex.homOfLE inf_le_left)) : AreNaturallyEquivalent F G := by
  let Q := InfinityCat.fullSubcomplex (B : SSet.{u}) {b | b.1 ∈ P}
  let r : ((B ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ⟶ (Q : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (range_le_fullSubcomplex _ fun x =>
      (vertex_mem_fullSubcomplex_iff _).1 x.2.2)
  let s : (Q : SSet.{u}) ⟶ ((B ⊓ InfinityCat.fullSubcomplex X P : X.Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (Q.ι ≫ B.ι) (le_inf (by rintro d _ ⟨x, rfl⟩; exact x.1.2)
      (range_le_fullSubcomplex _ fun x => (vertex_mem_fullSubcomplex_iff _).1 x.2))
  exact (areNaturallyEquivalent_of_comp_ι (f := F ≫ r) (g := G ≫ r) h).comp_right s

end InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {C : SymmetricMonoidalInfinityCategory.{u}} {A : SSet.{u}}

/-- The morphism that keeps one member of a family of boxes. -/
def BoxTuple.keepMember (U : BoxTuple n) (i : Fin U.card) :
    U ⟶ BoxTuple.of fun _ : Fin 1 => U.box i :=
  ⟨_, (isHom_opens_iff _).1 (OpenFam.toMember (opens.{0} U) i).2⟩

/-- The indices of families of boxes have no automorphism but the identity. -/
theorem eq_fst_comp_boxTuplesProj {H : (boxTuples.{u} n ⊗ A) ⊗ Δ[1] ⟶ NFin.{u}}
    (h₀ : ι₀ ≫ H = fst _ _ ≫ boxTuplesProj n) (h₁ : ι₁ ≫ H = fst _ _ ≫ boxTuplesProj n)
    (hH : IsInvertibleTransformation H) : H = fst _ _ ≫ fst _ _ ≫ boxTuplesProj n := by
  let α := fun x : (boxTuples.{u} n ⊗ A : SSet.{u}) _⦋0⦌ =>
    nerve.homEquiv (componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ x)
  have hα : ∀ x, α x = 𝟙 _ := fun x => by
    obtain ⟨⟨U⟩, a⟩ := x
    obtain ⟨U, rfl⟩ := ComposableArrows.mk₀_surjective U
    refine FinPtd.eq_id_of_forall_rho.{u, u} fun i => ?_
    let x : (boxTuples.{u} n ⊗ A : SSet.{u}) _⦋0⦌ := (ULift.up (ComposableArrows.mk₀ U), a)
    let y : (boxTuples.{u} n ⊗ A : SSet.{u}) _⦋0⦌ :=
      (ULift.up (ComposableArrows.mk₀ (BoxTuple.of fun _ : Fin 1 => U.box i)), a)
    let e : Edge x y := Edge.mk (boxTuplesEdge (BoxTuple.keepMember U i), A.σ 0 a)
      (Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl)) (A.δ_comp_σ_succ_apply 0 a))
      (Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl)) (A.δ_comp_σ_self_apply 0 a))
    have hy : α y = 𝟙 _ := by
      obtain ⟨g, -, ⟨s⟩, -⟩ := isInvertibleEdge_of_edge_eq
        (f := Edge.mk' (yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)))
        (f' := componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ y) (component_eq_app_σ H y) (hH y)
      exact FinPtd.eq_id_of_comp_eq_id.{u} (f := α y) (g := nerve.homEquiv g)
        ((nerve.homEquiv_comp s).trans (nerve.homEquiv_id _))
    have he : nerve.homEquiv (e.map (fst _ _ ≫ boxTuplesProj n : _ ⟶ nerve FinPtd.{u})) =
        FinPtd.rho.{u} U.card i :=
      (Category.id_comp (FinPtd.rho.{u} U.card i ≫ 𝟙 (FinPtd.of 1))).trans (Category.comp_id _)
    exact (congrArg (α x ≫ ·) he).symm.trans
      ((homEquiv_map_comp_componentEdge (D := FinPtd.{u}) H h₀ h₁ e).symm.trans
        ((congrArg (_ ≫ ·) hy).trans ((Category.comp_id _).trans he)))
  refine cylinder_hom_ext (Y := nerve FinPtd.{u}) h₀ h₁ fun x => ?_
  have hx : componentEdge (Y := nerve FinPtd.{u}) H h₀ h₁ x = Edge.id _ :=
    nerve.homEquiv.injective ((hα x).trans (nerve.homEquiv_id _).symm)
  exact (congrArg Edge.edge hx).trans (σ_naturality_apply (fst _ _ ≫ boxTuplesProj n) 0 x).symm

/-- Maps to the algebras over families of boxes are naturally equivalent if they are so as maps to
all maps out of families of boxes. -/
theorem areNaturallyEquivalent_of_comp_boxTupleAlgebras_ι
    {F G : A ⟶ (boxTupleAlgebras n C : SSet.{u})}
    (h : AreNaturallyEquivalent (F ≫ (boxTupleAlgebras n C).ι) (G ≫ (boxTupleAlgebras n C).ι)) :
    AreNaturallyEquivalent F G := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  let q := (ihom (boxTuples.{u} n)).map C.proj
  have hc (Z : SSet.{u}) : (SSet.const (homVertexEquiv _ NFin.{u} (boxTuplesProj n)) : Z ⟶ _) =
      curry (fst _ Z ≫ boxTuplesProj n) := rfl
  have hι : (boxTupleAlgebras n C).ι ≫ q = SSet.const (homVertexEquiv _ _ (boxTuplesProj n)) :=
    (congrArg (Subcomplex.homOfLE (inf_le_left.trans inf_le_left : boxTupleAlgebras n C ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (SSet.comp_const _ _)
  have hF (F : A ⟶ (boxTupleAlgebras n C : SSet.{u})) :
      uncurry ((F ≫ (boxTupleAlgebras n C).ι) ≫ q) = fst _ _ ≫ boxTuplesProj n := by
    rw [Category.assoc, hι, comp_const, hc, uncurry_curry]
  let K := (α_ _ A Δ[1]).hom ≫ uncurry (H ≫ q)
  have k₀ : ι₀ ≫ K = uncurry ((ι₀ ≫ H) ≫ q) := by
    rw [Category.assoc, uncurry_natural_left]
    rfl
  have k₁ : ι₁ ≫ K = uncurry ((ι₁ ≫ H) ≫ q) := by
    rw [Category.assoc, uncurry_natural_left]
    rfl
  have hK : IsInvertibleTransformation K := fun ⟨b, a⟩ => by
    let ev := q ≫ lift (SSet.const b) (𝟙 _) ≫ (ihom.ev (boxTuples.{u} n)).app _
    refine isInvertibleEdge_of_edge_eq ?_ ((hH a).map ev)
    change ev.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg _ ?_
    simp only [K, ev, uncurry_eq, ← Category.assoc]
    exact congrArg (· ≫ (ihom.ev _).app _) rfl
  refine areNaturallyEquivalent_of_comp_homOfLE (areNaturallyEquivalent_of_comp_homOfLE
    (SectionKan.areNaturallyEquivalent_lift_fibre (q := q) H h₀ h₁ ?_ hH))
  rw [hc, ← curry_uncurry (H ≫ q)]
  refine congrArg curry ((cancel_epi (α_ _ A Δ[1]).hom).1 ?_)
  exact eq_fst_comp_boxTuplesProj (H := K) (by rw [k₀, h₀, hF]) (by rw [k₁, h₁, hF]) hK

/-- **The comparison on boxes is unique**: two maps to `E_n`-algebras that are compared on boxes
with the same maps out of families of open subsets of `ℝⁿ` are naturally equivalent. -/
theorem IsComparedOnBoxes.areNaturallyEquivalent
    {S : ((ihom (nerve (OpenFam (ULift.{u} (Fin n → ℝ))))).obj C.total).Subcomplex}
    {Φ Φ' : (S : SSet.{u}) ⟶ (littleCubesAlgebras n C : SSet.{u})}
    (h : IsComparedOnBoxes n S (littleCubesAlgebras n C) Φ)
    (h' : IsComparedOnBoxes n S (littleCubesAlgebras n C) Φ') : AreNaturallyEquivalent Φ Φ' := by
  have := quasicategory_total C
  obtain ⟨R, hR, hR'⟩ := exists_isEquivalence_restriction_littleCubes n C
  have := hR'.1
  refine hR'.cancel_right (areNaturallyEquivalent_of_comp_boxTupleAlgebras_ι ?_)
  rw [Category.assoc, Category.assoc, hR]
  exact h.1.symm.trans h'.1

end FactorizationHomology
