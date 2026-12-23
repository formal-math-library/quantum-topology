import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# Cartesian structures invert coCartesian edges over active maps

By definition a Cartesian structure inverts the coCartesian edges over active maps to `⟨1⟩`. It
then inverts those over every active map `⟨m⟩ → ⟨k⟩`: source and target are products of tensor
products over the fibres of the map.

## Main results

* `ComplementaryLemmas.CartesianStructure.isInvertibleEdge_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.CartesianStructure

variable {O D : SSet.{u}}

/-- A coCartesian edge over a composite factors through a coCartesian edge over the first map, by a
coCartesian edge over the second. -/
theorem exists_isCoCartesianEdge_comp {B : Type u} [Category.{0} B] {q : O ⟶ nerve B}
    (hq : InnerFibration q) {a b c : O _⦋0⦌} {e : Edge a b} {f : Edge a c}
    (he : IsCoCartesianEdge q e.edge) (hf : IsCoCartesianEdge q f.edge) {r s t : B} {α : r ⟶ s}
    {β : s ⟶ t} (h₁ : q.app _ e.edge = ComposableArrows.mk₁ α)
    (h₂ : q.app _ f.edge = ComposableArrows.mk₁ (α ≫ β)) :
    ∃ g : Edge b c, q.app _ g.edge = ComposableArrows.mk₁ β ∧ IsCoCartesianEdge q g.edge ∧
      Nonempty (Edge.CompStruct e g f) := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex f.edge (f.src_eq.trans e.src_eq.symm)
    (ComposableArrows.mk₂ α β) ((nerve.δ₂_mk₂_eq _ _).trans h₁.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans h₂.symm)
  refine ⟨Edge.mk (O.δ 0 σ)
    ((δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm.trans
      ((congrArg (O.δ 0) hσ₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (S := O) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl σ).symm.trans
      ((congrArg (O.δ 0) hσ₁).trans f.tgt_eq)), ?_, ?_, ⟨Edge.CompStruct.mk σ hσ₂ rfl hσ₁⟩⟩
  · exact ((δ_naturality_apply q 0 σ).trans (congrArg _ hσ)).trans (nerve.δ₀_mk₂_eq _ _)
  · exact IsCoCartesianEdge.of_triangle hq σ (hσ₂.symm ▸ he) (hσ₁.symm ▸ hf)

/-- A morphism `e : x ⟶ y` is an isomorphism if `x` is the product of objects `c i`, and `y` is the
product of objects `d j` that are, by the maps `τ j`, the products of the `c i` over the fibres of
a map `σ`. -/
theorem isIso_of_products {C : Type*} [Category* C] {ι κ : Type*} (σ : ι → κ) {x y : C}
    {c : ι → C} {d w : κ → C} (e : x ⟶ y) (ε : ∀ i, x ⟶ c i) (φ : ∀ j, y ⟶ d j)
    (γ : ∀ j, x ⟶ w j) (τ : ∀ j, w j ⟶ d j) [∀ j, IsIso (τ j)]
    (η : ∀ j (i : {i // σ i = j}), w j ⟶ c i.1)
    (hx : ∀ z, Function.Bijective fun (f : z ⟶ x) i => f ≫ ε i)
    (hy : ∀ z, Function.Injective fun (f : z ⟶ y) j => f ≫ φ j)
    (hw : ∀ j z, Function.Injective fun (f : z ⟶ w j) i => f ≫ η j i)
    (h₁ : ∀ j, e ≫ φ j = γ j ≫ τ j) (h₂ : ∀ j i, γ j ≫ η j i = ε i.1) : IsIso e := by
  refine isIso_of_yoneda_map_bijective e fun z => ⟨fun f f' h => (hx z).1 (funext fun i => ?_),
    fun g => ?_⟩
  · have h' : f ≫ γ (σ i) = f' ≫ γ (σ i) := by
      rw [← cancel_mono (τ (σ i)), Category.assoc, Category.assoc, ← h₁, reassoc_of% h]
    change f ≫ ε i = f' ≫ ε i
    rw [← h₂ (σ i) ⟨i, rfl⟩, reassoc_of% h']
  · obtain ⟨f, hf⟩ := (hx z).2 fun i => (g ≫ φ (σ i) ≫ inv (τ (σ i))) ≫ η (σ i) ⟨i, rfl⟩
    refine ⟨f, hy z (funext fun j => ?_)⟩
    have h' : f ≫ γ j = g ≫ φ j ≫ inv (τ j) := by
      refine hw j z (funext ?_)
      rintro ⟨i, rfl⟩
      exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (h₂ _ _)).trans (congrFun hf i))
    change (f ≫ e) ≫ φ j = g ≫ φ j
    rw [Category.assoc, h₁, reassoc_of% h', IsIso.inv_hom_id, Category.comp_id]

/-- The map of pointed finite sets that numbers the fibre of `σ` over `j` and sends the other points
to the base point. -/
def toFibre {m k : ℕ} (σ : Fin m → Fin k) (j : Fin k) :
    FinPtd.of.{u} m ⟶ FinPtd.of (Fintype.card {i // σ i = j}) :=
  fun i => if h : σ i = j then some (Fintype.equivFin {i // σ i = j} ⟨i, h⟩) else none

/-- Folding the fibre of an active map `α` over `j` is `α` followed by the projection to `j`. -/
theorem toFibre_fold {m k : ℕ} {α : FinPtd.of.{u} m ⟶ FinPtd.of k} {σ : Fin m → Fin k}
    (hσ : ∀ i, α i = some (σ i)) (j : Fin k) :
    toFibre σ j ≫ FinPtd.fold _ = α ≫ FinPtd.rho k j := by
  funext i
  change (toFibre σ j i).bind (FinPtd.fold _) = (α i).bind (FinPtd.rho k j)
  rw [hσ i, Option.bind_some, toFibre, FinPtd.rho]
  by_cases h : σ i = j
  · rw [dif_pos h, if_pos h]
    rfl
  · rw [dif_neg h, if_neg h]
    rfl

/-- A point of the fibre of `σ` over `j` is projected from the fibre as from the source. -/
theorem toFibre_rho {m k : ℕ} (σ : Fin m → Fin k) (j : Fin k) (i : {i // σ i = j}) :
    toFibre.{u} σ j ≫ FinPtd.rho _ (Fintype.equivFin _ i) = FinPtd.rho m i.1 := by
  funext i'
  change (toFibre σ j i').bind (FinPtd.rho _ _) = FinPtd.rho m i.1 i'
  rw [toFibre]
  by_cases h : σ i' = j
  · rw [dif_pos h, Option.bind_some, FinPtd.rho, FinPtd.rho]
    simp [Subtype.ext_iff]
  · rw [dif_neg h, FinPtd.rho, if_neg fun (hi : i' = i.1) => h (hi ▸ i.2)]
    rfl

variable {q : O ⟶ NFin.{u}} {π : O ⟶ D}

/-- A Cartesian structure sends an object to the product of its values at the members. -/
theorem isProductCone_of_rho (h : IsCartesianStructure (q ≫ nfinIso.hom) π) {x : O _⦋0⦌} {n : ℕ}
    (hx : q.app _ x = NFin.pt n) {c : Fin n → O _⦋0⦌} (e : ∀ i, Edge x (c i))
    (he : ∀ i, q.app _ (e i).edge = (NFin.rho n i).edge)
    (he' : ∀ i, IsCoCartesianEdge q (e i).edge) :
    IsProductCone (Fan.mk (hoObj (π.app _ x))
      fun i => HomotopyCategory.homMk ((e i).map π).toTruncated) :=
  h.1.1.2.2 n x c e ((congrArg (nfinIso.hom.app _) hx).trans (nfinIso_hom_pt n)) fun i =>
    ⟨(congrArg (nfinIso.hom.app _) (he i)).trans (nfinIso_hom_rho n i),
      isCocartesianEdge_of_iso (Iso.refl O) nfinIso (Category.id_comp _) (he' i)⟩

/-- A Cartesian structure inverts the coCartesian edges over the maps `⟨n⟩ → ⟨1⟩`. -/
theorem isEquivalenceEdge_of_fold (h : IsCartesianStructure (q ≫ nfinIso.hom) π) {n : ℕ}
    {e : O _⦋1⦌} (he : q.app _ e = (NFin.fold n).edge) (he' : IsCoCartesianEdge q e) :
    IsEquivalenceEdge (π.app _ e) :=
  h.1.2.2 n (FinPointed.fold n) (isActive_fold n) e
    ((congrArg (nfinIso.hom.app _) he).trans (ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl rfl)))
    (isCocartesianEdge_of_iso (Iso.refl O) nfinIso (Category.id_comp _) he')

/-- A map out of the image of an object lifts to a coCartesian edge. -/
theorem exists_edge_of_app_eq (hq : IsCoCartesianFibration q) {x : O _⦋0⦌} {s t : FinPtd.{u}}
    (hx : q.app _ x = nerveEquiv.symm s) (f : s ⟶ t) :
    ∃ (y : O _⦋0⦌) (e : Edge x y), q.app _ e.edge = ComposableArrows.mk₁ f ∧
      IsCoCartesianEdge q e.edge := by
  obtain rfl := nerveEquiv.symm_apply_eq.1 hx.symm
  exact hq.exists_edge x f

/-- The image of the target of an edge. -/
theorem app_eq_of_edge {x y : O _⦋0⦌} {s t : FinPtd.{u}} {f : s ⟶ t} (e : Edge x y)
    (he : q.app _ e.edge = ComposableArrows.mk₁ f) : q.app _ y = nerveEquiv.symm t :=
  (congrArg (q.app _) e.tgt_eq).symm.trans ((δ_naturality_apply q 0 _).trans
    ((congrArg (NFin.δ 0) he).trans (nerve.edgeMk f).tgt_eq))

/-- **A Cartesian structure inverts the coCartesian edges over active maps.** -/
theorem isInvertibleEdge_of_isCoCartesianEdge (hq : IsCoCartesianFibration q)
    (h : IsCartesianStructure (q ≫ nfinIso.hom) π) {e : O _⦋1⦌} (he : IsCoCartesianEdge q e)
    {m k : FinPtd.{u}} {α : m ⟶ k} (hαe : q.app _ e = ComposableArrows.mk₁ α)
    (hα : ∀ i, α i ≠ none) : D.IsInvertibleEdge (π.app _ e) := by
  have := h.1.1.2.1
  obtain ⟨m⟩ := m
  obtain ⟨k⟩ := k
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin m → Fin k, ∀ i, α i = some (σ i) :=
    Classical.skolem.1 fun i => Option.ne_none_iff_exists'.1 (hα i)
  let E : Edge (O.δ 1 e) (O.δ 0 e) := Edge.mk e rfl rfl
  have hx : q.app _ (O.δ 1 e) = NFin.pt m := (δ_naturality_apply q 1 e).trans
    ((congrArg (NFin.δ 1) hαe).trans (nerve.edgeMk α).src_eq)
  choose c ε hε hε' using fun i => exists_edge_of_app_eq hq hx (FinPtd.rho m i)
  choose d u hu hu' using fun j => exists_edge_of_app_eq hq hx (α ≫ FinPtd.rho k j)
  choose w γ hγ hγ' using fun j => exists_edge_of_app_eq hq hx (toFibre σ j)
  choose φ hφ hφ' cφ using fun j =>
    exists_isCoCartesianEdge_comp hq.1 (e := E) (f := u j) he (hu' j) hαe (hu j)
  choose τ hτ hτ' cτ using fun j => exists_isCoCartesianEdge_comp hq.1 (hγ' j) (hu' j) (hγ j)
    ((hu j).trans (congrArg ComposableArrows.mk₁ (toFibre_fold hσ j).symm))
  choose η hη hη' cη using fun j i => exists_isCoCartesianEdge_comp hq.1 (hγ' j) (hε' i.1) (hγ j)
    ((hε i.1).trans (congrArg ComposableArrows.mk₁ (toFibre_rho σ j i).symm))
  have : ∀ j, IsIso (HomotopyCategory.homMk ((τ j).map π).toTruncated) := fun j =>
    isIso_homMk _ (isEquivalenceEdge_of_fold h (hτ j) (hτ' j))
  refine (isInvertibleEdge_iff_isIso_homMk (E.map π)).2 (isIso_of_products σ _
    (fun i => HomotopyCategory.homMk ((ε i).map π).toTruncated)
    (fun j => HomotopyCategory.homMk ((φ j).map π).toTruncated)
    (fun j => HomotopyCategory.homMk ((γ j).map π).toTruncated)
    (fun j => HomotopyCategory.homMk ((τ j).map π).toTruncated)
    (fun j i => HomotopyCategory.homMk ((η j i).map π).toTruncated)
    (bijective_of_isProductCone (isProductCone_of_rho h hx ε hε hε'))
    (fun z => (bijective_of_isProductCone
      (isProductCone_of_rho h (app_eq_of_edge E hαe) φ hφ hφ') z).1)
    (fun j z f f' hf => ?_) (fun j => ?_) fun j i => ?_)
  · exact (bijective_of_isProductCone (isProductCone_of_rho h (app_eq_of_edge (γ j) (hγ j))
      (fun i => η j ((Fintype.equivFin _).symm i))
      (fun i => (hη j _).trans (by rw [Equiv.apply_symm_apply]; rfl)) fun i => hη' j _) z).1
        (funext fun i => congrFun hf ((Fintype.equivFin _).symm i))
  · exact (HomotopyCategory.homMk_comp_homMk ((cφ j).some.map π).toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk ((cτ j).some.map π).toTruncated).symm
  · exact HomotopyCategory.homMk_comp_homMk ((cη j i).some.map π).toTruncated

end ComplementaryLemmas.CartesianStructure

end
