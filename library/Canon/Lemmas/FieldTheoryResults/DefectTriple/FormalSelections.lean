/-
Morphisms into formal unions split over the parts.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FormalUnion
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Selections

/-!
# Selections for formal unions

When every object has a point, a morphism of formal unions knows the targets of its objects from
its image.  So formal unions have selections, and a property of objects that is invariant under
isomorphism holds for all objects of a disjoint union exactly when it holds for those of the parts.

See more: Ayala–Francis, *Factorization homology of topological manifolds*, proof of Lemma 2.16.

## Main results

* `FieldTheoryResults.DefectTriple.FormalUnion.hasSelections_points`
* `FieldTheoryResults.DefectTriple.FormalUnion.forall_atom_iff_of_isDisjointUnion`
-/

open CategoryTheory Set Topology InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple.FormalUnion

variable {A : Type 1} [Category.{0} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)] {UA : A ⥤ Type}

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- A finite family of formal unions is the family of parts of one union. -/
theorem exists_parts {ι : Type} [Finite ι] (M : ι → FormalUnion UA) :
    ∃ (b : FormalUnion UA) (k : ι → ℕ) (σ : ∀ j, Fin (k j) → Fin b.card),
      (Function.Bijective fun p : Σ j, Fin (k j) => σ p.1 p.2) ∧
        (fun j => part b (σ j)) = M := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (M i).card)
  refine ⟨⟨m, fun c => (M (e.symm c).1).atom (e.symm c).2⟩, fun j => (M j).card,
    fun j i => e ⟨j, i⟩, e.bijective, funext fun j => ?_⟩
  refine congrArg (FormalUnion.mk (UA := UA) (M j).card) (funext fun i => ?_)
  exact congrArg (fun p : Σ j, Fin (M j).card => (M p.1).atom p.2) (e.symm_apply_apply ⟨j, i⟩)

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- Isomorphic unions have isomorphic objects. -/
theorem exists_iso_atom {a b : FormalUnion UA} (φ : a ≅ b) (i : Fin a.card) :
    Nonempty (a.atom i ≅ b.atom (target φ.hom i)) := by
  let G : Data b a := φ.inv.1
  have h₁ : ∀ p, φ.hom.1 i = p →
      (⟨(G p.1).1, p.2 ≫ (G p.1).2⟩ : Σ c : Fin a.card, (a.atom i ⟶ a.atom c)) = ⟨i, 𝟙 _⟩ :=
    fun p hp => hp ▸ congrFun (congrArg Subtype.val φ.hom_inv_id) i
  have h₂ : ∀ (j : Fin b.card) (q : Σ c : Fin a.card, (b.atom j ⟶ a.atom c)), G j = q →
      (⟨(φ.hom.1 q.1).1, q.2 ≫ (φ.hom.1 q.1).2⟩ : Σ c : Fin b.card, (b.atom j ⟶ b.atom c)) =
        ⟨j, 𝟙 _⟩ :=
    fun j q hq => hq ▸ congrFun (congrArg Subtype.val φ.inv_hom_id) j
  change Nonempty (a.atom i ≅ b.atom (φ.hom.1 i).1)
  obtain ⟨j, u, hu⟩ : ∃ (j : Fin b.card) (u : a.atom i ⟶ b.atom j), φ.hom.1 i = ⟨j, u⟩ :=
    ⟨_, _, rfl⟩
  rw [hu]
  obtain ⟨i', v, hv⟩ : ∃ (i' : Fin a.card) (v : b.atom j ⟶ a.atom i'), G j = ⟨i', v⟩ :=
    ⟨_, _, rfl⟩
  have e₁ := h₁ _ hu
  dsimp only at e₁
  rw [hv] at e₁
  dsimp only at e₁
  obtain ⟨rfl, e₁⟩ := Sigma.mk.inj e₁
  have e₂ := h₂ j _ hv
  dsimp only at e₂
  rw [hu] at e₂
  dsimp only at e₂
  exact ⟨⟨u, v, eq_of_heq e₁, eq_of_heq (Sigma.mk.inj e₂).2⟩⟩

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- A disjoint union of parts is isomorphic to the whole over the parts. -/
theorem exists_iso_part {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {U : C ⥤ Type*} {ι : Type} {M : ι → C} {S S' : C} {inc : ∀ i, M i ⟶ S}
    {inc' : ∀ i, M i ⟶ S'} (h : IsDisjointUnion U M S inc) (h' : IsDisjointUnion U M S' inc') :
    ∃ φ : S ≅ S', ∀ i, inc i ≫ φ.hom = inc' i := by
  obtain ⟨u, hu⟩ := h.2.2.2.2 S' inc' h'.1 h'.2.1
  obtain ⟨v, hv⟩ := h'.2.2.2.2 S inc h.1 h.2.1
  exact ⟨⟨u, v, h.hom_ext fun i => by rw [← Category.assoc, hu, hv, Category.comp_id],
    h'.hom_ext fun i => by rw [← Category.assoc, hv, hu, Category.comp_id]⟩, hu⟩

variable (hne : ∀ X : A, Nonempty (UA.obj X)) {b : FormalUnion UA}

include hne in
omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- Having image in a part is a condition on the targets. -/
theorem range_subset_incl_iff {k : ℕ} {σ : Fin k → Fin b.card} (hσ : Function.Injective σ)
    {a : FormalUnion UA} (f : a ⟶ b) :
    range ((points UA).map f) ⊆ range ((points UA).map (incl hσ)) ↔
      ∀ i, target f i ∈ range σ := by
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨x⟩ := hne (a.atom i)
    obtain ⟨⟨j, y⟩, hj⟩ := h ⟨⟨i, x⟩, rfl⟩
    exact ⟨j, congrArg Sigma.fst hj⟩
  · obtain ⟨g, rfl⟩ := exists_comp_incl_eq hσ f h
    rw [range_map_comp']
    exact image_subset_range _ _

variable (hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

include hne hA in
/-- **Formal unions of objects with points have selections.** -/
theorem hasSelections_points : HasSelections (points UA) := by
  refine
    { injective_map := fun f => injective_map f
      exists_isDisjointUnion := fun ι _ M =>
        let ⟨S, inc, h, _⟩ := exists_isDisjointUnion hA ι M
        ⟨S, inc, h⟩
      isEmbedding_comp := fun {ι} _ {M S inc} h j Z => ?_
      exists_comp_eq := fun {ι} _ {M S inc} h j {Z} f hf => ?_
      isClopen_range_subset := fun {ι} _ {M S inc} h j Z => ?_
      exists_decomposition := fun {ι} _ {M S inc} h {Z} f => ?_ }
  all_goals
    obtain ⟨b, k, σ, hσ, rfl⟩ := exists_parts M
    have hinj : ∀ j, Function.Injective (σ j) := fun j _ _ e =>
      eq_of_heq (Sigma.mk.inj (hσ.1 (a₁ := ⟨j, _⟩) (a₂ := ⟨j, _⟩) e)).2
    obtain ⟨φ, hφ⟩ := exists_iso_part (isDisjointUnion_part hA σ hσ) h
    have hrange : ∀ (j : ι) {Z : FormalUnion UA} (f : Z ⟶ S),
        range ((points UA).map f) ⊆ range ((points UA).map (inc j)) ↔
          ∀ i, target (f ≫ φ.inv) i ∈ range (σ j) := fun j Z f => by
      rw [← range_subset_incl_iff hne (hinj j), ← hφ j, range_map_comp', range_map_comp']
      refine ⟨fun hr => ?_, fun hr => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := hr hy
        rwa [← (points UA).map_comp_apply, φ.hom_inv_id, (points UA).map_id_apply]
      · intro y hy
        refine ⟨(points UA).map φ.inv y, hr ⟨y, hy, rfl⟩, ?_⟩
        rw [← (points UA).map_comp_apply, φ.inv_hom_id, (points UA).map_id_apply]
  · let H : (Z ⟶ b) ≃ₜ (Z ⟶ S) :=
      { toFun := fun f => f ≫ φ.hom
        invFun := fun f => f ≫ φ.inv
        left_inv := fun f => by simp
        right_inv := fun f => by simp
        continuous_toFun := (continuous_comp hA _ _ _).comp
          (continuous_id.prodMk continuous_const)
        continuous_invFun := (continuous_comp hA _ _ _).comp
          (continuous_id.prodMk continuous_const) }
    convert H.isEmbedding.comp (isEmbedding_comp_incl hA (hinj j) Z) using 1
    funext g
    exact (congrArg (g ≫ ·) (hφ j)).symm.trans (Category.assoc _ _ _).symm
  · obtain ⟨g, hg⟩ := exists_comp_incl_eq (hinj j) (f ≫ φ.inv) ((hrange j f).1 hf)
    exact ⟨g, (congrArg (g ≫ ·) (hφ j)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ φ.hom) hg).trans (by simp)))⟩
  · have e : {f : Z ⟶ S | range ((points UA).map f) ⊆ range ((points UA).map (inc j))} =
        (fun f : Z ⟶ S => f ≫ φ.inv) ⁻¹'
          ((fun g : Z ⟶ b => target g) ⁻¹' {t | ∀ i, t i ∈ range (σ j)}) :=
      Set.ext fun f => hrange j f
    rw [e]
    exact ((isClopen_discrete _).preimage (isLocallyConstant_target Z b).continuous).preimage
      ((continuous_comp hA _ _ _).comp (continuous_id.prodMk continuous_const))
  · classical
    let e : (Σ j, Fin (k j)) ≃ Fin b.card := Equiv.ofBijective _ hσ
    let p : Fin Z.card → ι := fun i => (e.symm (target (f ≫ φ.inv) i)).1
    let l : ι → ℕ := fun j => Fintype.card {i // p i = j}
    let τ : ∀ j, Fin (l j) → Fin Z.card :=
      fun j i => ((Fintype.equivFin {i // p i = j}).symm i).1
    have hτ : Function.Bijective fun q : Σ j, Fin (l j) => τ q.1 q.2 :=
      ((Equiv.sigmaCongrRight fun j => (Fintype.equivFin {i // p i = j}).symm).trans
        (Equiv.sigmaFiberEquiv p)).bijective
    refine ⟨_, _, isDisjointUnion_part hA τ hτ, fun j => (hrange j _).2 fun i => ?_⟩
    have hp : p (τ j i) = j := ((Fintype.equivFin {i // p i = j}).symm i).2
    refine ⟨hp ▸ (e.symm (target (f ≫ φ.inv) (τ j i))).2, ?_⟩
    rw [Category.assoc]
    change _ = target (f ≫ φ.inv) (τ j i)
    refine Eq.trans ?_ (e.apply_symm_apply _)
    have key : ∀ (q : Σ j, Fin (k j)) (hq : q.1 = j), σ j (hq ▸ q.2) = e q := by
      rintro ⟨_, c⟩ rfl
      rfl
    exact key _ hp

include hA in
/-- A property invariant under isomorphism holds for all objects of a disjoint union exactly when
it holds for all objects of the parts. -/
theorem forall_atom_iff_of_isDisjointUnion {P : A → Prop}
    (hP : ∀ X Y : A, Nonempty (X ≅ Y) → P X → P Y) {ι : Type} [Finite ι]
    {M : ι → FormalUnion UA} {S : FormalUnion UA} {inc : ∀ i, M i ⟶ S}
    (h : IsDisjointUnion (points UA) M S inc) :
    (∀ c, P (S.atom c)) ↔ ∀ i c, P ((M i).atom c) := by
  obtain ⟨b, k, σ, hσ, rfl⟩ := exists_parts M
  obtain ⟨φ, -⟩ := exists_iso_part (isDisjointUnion_part hA σ hσ) h
  refine ⟨fun hS j c => ?_, fun hM c => ?_⟩
  · obtain ⟨e⟩ := exists_iso_atom φ (σ j c)
    exact hP _ _ ⟨e.symm⟩ (hS _)
  · obtain ⟨e⟩ := exists_iso_atom φ.symm c
    obtain ⟨⟨j, i⟩, hji⟩ := hσ.2 (target φ.symm.hom c)
    exact hP _ _ ⟨e.symm⟩ (hji ▸ hM j i)

end FieldTheoryResults.DefectTriple.FormalUnion

end
