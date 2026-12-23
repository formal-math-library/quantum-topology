/-
Symmetric monoidal ∞-categories from bicategories over pointed finite sets.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.RelativeProduct
import Canon.Lemmas.Checks.InfinityCat.SymmetricMonoidalOperad
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Symmetric monoidal Duskin nerves

The Duskin nerve of a bicategory over the category of pointed finite sets is a symmetric monoidal
∞-category if every arrow has a coCartesian 1-cell above it and if every object over `{*, 1, …, n}`
is the product of `n` objects over `{*, 1}`, which can be prescribed, by coCartesian 1-cells.

* `ComparisonTheorems.TCPresentation.IsProductCone.of_comp_iso`: products do not depend on the choice of
  the 1-cells up to equivalence.
* `ComparisonTheorems.TCPresentation.isSymmetricMonoidal_of_cells`: the criterion.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite InfinityCat Published2.DuskinNerve

universe u v w w'

namespace ComparisonTheorems.TCPresentation

section Equivalence

variable {B : Type v} [Bicategory.{w, w'} B] {z z' : B}

/-- Composition with a 1-cell that has an inverse is an equivalence. -/
theorem isEquivalence_postcomposing {v : z' ⟶ z} {u : z ⟶ z'} (α : v ≫ u ≅ 𝟙 z') (β : u ≫ v ≅ 𝟙 z)
    (y : B) : ((postcomposing y z' z).obj v).IsEquivalence :=
  (CategoryTheory.Equivalence.mk ((postcomposing y z' z).obj v) ((postcomposing y z z').obj u)
    ((rightUnitorNatIso y z').symm ≪≫ (postcomposing y z' z').mapIso α.symm ≪≫
      (associatorNatIsoLeft y v u).symm)
    (associatorNatIsoLeft y u v ≪≫ (postcomposing y z z).mapIso β ≪≫
      rightUnitorNatIso y z)).isEquivalence_functor

/-- A left inverse that has a right inverse is an inverse. -/
def compIsoId {v v' : z' ⟶ z} {u : z ⟶ z'} (α : v ≫ u ≅ 𝟙 z') (β : u ≫ v' ≅ 𝟙 z) : u ≫ v ≅ 𝟙 z :=
  whiskerLeftIso u ((ρ_ v).symm ≪≫ whiskerLeftIso v β.symm ≪≫ (α_ v u v').symm ≪≫
    whiskerRightIso α v' ≪≫ λ_ v') ≪≫ β

end Equivalence

variable {B : Type v} [Bicategory.{w, w'} B]

section

variable {D : Type (max v w w')} [Category.{0} D]
  {p : duskinNerve B ⟶ nerve D} {π₀ : B → D} {π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)}
  (hπ : ∀ {x y : B} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ (π f))

include hπ in
/-- Products do not depend on the choice of the 1-cells up to equivalence. -/
theorem IsProductCone.of_comp_iso {n : ℕ} {x : B} {z z' : Fin n → B} {e : ∀ i, x ⟶ z i}
    {e' : ∀ i, x ⟶ z' i} (he : IsProductCone π e) (v : ∀ i, z' i ⟶ z i) (β : ∀ i, e' i ≫ v i ≅ e i)
    (hv : ∀ i y, ((postcomposing y (z' i) (z i)).obj (v i)).IsEquivalence) :
    IsProductCone π e' where
  exists_comp_iso {y} b h hb := by
    obtain ⟨g, hg, k⟩ := he.exists_comp_iso b (fun i => h i ≫ v i) fun i => by
      rw [← comp_eq_of_iso hπ (β i), ← Category.assoc, hb i, comp_eq_of_iso hπ (Iso.refl _)]
    refine ⟨g, hg, fun i => ?_⟩
    obtain ⟨k⟩ := k i
    have := hv i y
    exact ⟨((postcomposing y (z' i) (z i)).obj (v i)).preimageIso
      (α_ _ _ _ ≪≫ whiskerLeftIso g (β i) ≪≫ k)⟩
  bijective {y} g g' h := by
    have := fun i => hv i y
    let Ψ (i : Fin n) : (g ≫ e' i ⟶ g' ≫ e' i) ≃ (g ≫ e i ⟶ g' ≫ e i) :=
      (Functor.FullyFaithful.ofFullyFaithful
        ((postcomposing y (z' i) (z i)).obj (v i))).homEquiv.trans
          (Iso.homCongr (α_ _ _ _ ≪≫ whiskerLeftIso g (β i)) (α_ _ _ _ ≪≫ whiskerLeftIso g' (β i)))
    refine (Function.Bijective.of_comp_iff' (Equiv.piCongrRight Ψ).bijective _).1 ?_
    convert he.bijective g g' h using 1
    funext θ i
    change (α_ _ _ _ ≪≫ whiskerLeftIso g (β i)).inv ≫ (θ ▷ e' i) ▷ v i ≫
      (α_ _ _ _ ≪≫ whiskerLeftIso g' (β i)).hom = θ ▷ e i
    simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom, Category.assoc]
    rw [← whiskerRight_comp_assoc, ← whisker_exchange, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
      whiskerLeft_id, Category.id_comp]

/-- Two coCartesian 1-cells over the same arrow differ by a coCartesian 1-cell over an identity. -/
theorem exists_coCartesian_comp_iso {x y z : B} {f : x ⟶ y} {e : x ⟶ z}
    (hf : IsCoCartesianEdge p (cellEdge f)) (he : IsCoCartesianEdge p (cellEdge e))
    (h : p.app _ (cellEdge f) = p.app _ (cellEdge e)) :
    ∃ v : y ⟶ z, Nonempty (f ≫ v ≅ e) ∧ IsCoCartesianEdge p (cellEdge v) ∧
      p.app _ (cellEdge v) = p.app _ (cellEdge (𝟙 y)) := by
  obtain ⟨σ, h₂, h₁, hσ⟩ := hf.exists_two_simplex (cellEdge e)
    ((δ_one_cellEdge e).trans (δ_one_cellEdge f).symm) ((nerve D).σ 1 (p.app _ (cellEdge f)))
    (SSet.δ_comp_σ_succ_apply 1 _) ((SSet.δ_comp_σ_self_apply 1 _).trans h)
  obtain ⟨v, hv⟩ := exists_cellEdge_eq (E := (duskinNerve B).δ 0 σ)
    ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (by decide) σ).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₂).trans (δ_zero_cellEdge f)))
    ((SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).symm.trans
      ((congrArg ((duskinNerve B).δ 0) h₁).trans (δ_zero_cellEdge e)))
  obtain ⟨θ, -⟩ := exists_cellTriangle_eq h₂ hv.symm h₁
  refine ⟨v, ⟨θ⟩, ?_, ?_⟩
  · rw [hv]
    exact IsCoCartesianEdge.of_triangle (innerFibration_of_quasicategory_nerve p) σ (h₂ ▸ hf)
      (h₁ ▸ he)
  · obtain ⟨s, hs⟩ := cellEdge_id y
    have hs' : s = (duskinNerve B).δ 0 (cellEdge f) := by
      rw [δ_zero_cellEdge, ← δ_one_cellEdge (𝟙 y), hs]
      exact (SSet.δ_comp_σ_succ_apply 0 s).symm
    rw [hv, SSet.δ_naturality_apply, hσ, hs, SSet.σ_naturality_apply, hs', SSet.δ_naturality_apply]
    exact SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _

include hπ in
/-- The 1-cells of a family of coCartesian 1-cells over the arrows of a product are those of a
product. -/
theorem IsProductCone.of_isCoCartesianEdge {n : ℕ} {x : B} {z z' : Fin n → B} {e : ∀ i, x ⟶ z i}
    {e' : ∀ i, x ⟶ z' i} (he : IsProductCone π e) (h : ∀ i, IsCoCartesianEdge p (cellEdge (e i)))
    (h' : ∀ i, IsCoCartesianEdge p (cellEdge (e' i)))
    (hp : ∀ i, p.app _ (cellEdge (e' i)) = p.app _ (cellEdge (e i))) : IsProductCone π e' := by
  have hid (y : B) : IsCoCartesianEdge p (cellEdge (𝟙 y)) := by
    obtain ⟨s, hs⟩ := cellEdge_id y
    exact hs ▸ isCoCartesianEdge_σ_zero (innerFibration_of_quasicategory_nerve p) s
  choose v β hv hpv using fun i => exists_coCartesian_comp_iso (h' i) (h i) (hp i)
  choose u α hu hpu using fun i => exists_coCartesian_comp_iso (hv i) (hid _) (hpv i)
  choose v' α' hv' hpv' using fun i => exists_coCartesian_comp_iso (hu i) (hid _) (hpu i)
  exact he.of_comp_iso hπ v (fun i => (β i).some) fun i =>
    isEquivalence_postcomposing (α i).some (compIsoId (α i).some (α' i).some)

end

/-- **A bicategory over the category of pointed finite sets is symmetric monoidal** if every arrow
has a coCartesian 1-cell above it and the objects over `{*, 1, …, n}` are the products of the
families of `n` objects over `{*, 1}`. -/
theorem isSymmetricMonoidal_of_cells {p : duskinNerve B ⟶ NFin.{max v w w'}}
    {π₀ : B → FinPtd.{max v w w'}} {π : ∀ {x y : B}, (x ⟶ y) → (π₀ x ⟶ π₀ y)}
    (hπ : ∀ {x y : B} (f : x ⟶ y), p.app _ (cellEdge f) = ComposableArrows.mk₁ (π f))
    (h : ∀ (x : B) {m : FinPtd.{max v w w'}} (φ : π₀ x ⟶ m), ∃ (y : B) (e : x ⟶ y),
      ComposableArrows.mk₁ (π e) = ComposableArrows.mk₁ φ ∧ IsCoCartesianCell π e)
    (h' : ∀ (n : ℕ) (x : B), π₀ x = FinPtd.of n → ∃ (z : Fin n → B) (e : ∀ i, x ⟶ z i),
      (∀ i, ComposableArrows.mk₁ (π (e i)) = ComposableArrows.mk₁ (FinPtd.rho n i)) ∧
        (∀ i, IsCoCartesianCell π (e i)) ∧ IsProductCone π e)
    (h'' : ∀ (n : ℕ) (z : Fin n → B), (∀ i, π₀ (z i) = FinPtd.of 1) →
      ∃ (x : B) (e : ∀ i, x ⟶ z i), π₀ x = FinPtd.of n ∧
        ∀ i, ComposableArrows.mk₁ (π (e i)) = ComposableArrows.mk₁ (FinPtd.rho n i) ∧
          IsCoCartesianCell π (e i)) : IsSymmetricMonoidal p := by
  have hc : IsCoCartesianFibration p := by
    refine ⟨innerFibration_of_quasicategory_nerve p, fun x f hf => ?_⟩
    obtain ⟨x, rfl⟩ := exists_cellVertex_eq x
    obtain ⟨φ, hφ⟩ := exists_eq_mk₁ f ((congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0)
      hf).trans (app_cellVertex_obj hπ x)) rfl
    obtain ⟨y, e, he, he'⟩ := h x φ
    exact ⟨cellEdge e, δ_one_cellEdge e, (hπ e).trans (he.trans hφ.symm), he'.isCoCartesianEdge hπ⟩
  refine Checks.SymmetricMonoidalOperad.isSymmetricMonoidal_iff_isInfinityOperad.2
    ⟨hc, inferInstance, fun x g _ => hc.2 x g, fun n x e hx he => ?_, fun n c hc' => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_cellVertex_eq x
    choose z hz using fun i => exists_cellVertex_eq ((duskinNerve B).δ 0 (e i))
    choose e' he' using fun i => exists_cellEdge_eq (he i).1 (hz i).symm
    obtain rfl : (fun i => cellEdge (e' i)) = e := funext he'
    obtain ⟨y, f, hf, hf', hf''⟩ := h' n x ((app_cellVertex_obj hπ x).symm.trans
      (congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hx))
    exact (hf''.of_isCoCartesianEdge hπ (fun i => (hf' i).isCoCartesianEdge hπ)
      (fun i => (he i).2.2) fun i => (he i).2.1.trans
        ((hf i).symm.trans (hπ (f i)).symm)).isRelativeProduct hπ
  · choose z hz using fun i => exists_cellVertex_eq (c i)
    obtain ⟨x, e, hx, he⟩ := h'' n z fun i => (app_cellVertex_obj hπ (z i)).symm.trans
      (congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0)
        ((congrArg (p.app _) (hz i)).trans (hc' i)))
    exact ⟨cellVertex x, fun i => cellEdge (e i),
      ComposableArrows.ext₀ ((app_cellVertex_obj hπ x).trans hx), fun i => ⟨δ_one_cellEdge _,
        (δ_zero_cellEdge _).trans (hz i), (hπ _).trans (he i).1, (he i).2.isCoCartesianEdge hπ⟩⟩

end ComparisonTheorems.TCPresentation
