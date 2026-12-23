import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothPointCoproduct
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement

/-!
# The universal refinement of two affines smooth over a prestack

Two affines smooth over a prestack have a third one, smooth over both, through which every dg point
lying over both passes in exactly one way up to homotopy: their coproduct in the homotopy category
of dg points, the affine of their fibre product.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.2, 4.1.

## Main results

* `DerivedGeometry.Prestack.exists_coproduct_smoothPoints`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet (edgeClass)

noncomputable section

namespace CategoryTheory

/-- A fully faithful functor reflects coproducts. -/
theorem existsUnique_of_fullyFaithful {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.Full] [F.Faithful] {a b m : C} (i₁ : a ⟶ m) (i₂ : b ⟶ m) {c : D} {u₁ : F.obj a ⟶ c}
    {u₂ : F.obj b ⟶ c} (j : F.obj m ≅ c) (h₁ : F.map i₁ ≫ j.hom = u₁)
    (h₂ : F.map i₂ ≫ j.hom = u₂)
    (hc : ∀ (z : D) (p₁ : F.obj a ⟶ z) (p₂ : F.obj b ⟶ z), ∃! t, u₁ ≫ t = p₁ ∧ u₂ ≫ t = p₂)
    (z : C) (p₁ : a ⟶ z) (p₂ : b ⟶ z) : ∃! t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂ := by
  subst h₁ h₂
  obtain ⟨t₀, ⟨e₁, e₂⟩, huniq⟩ := hc (F.obj z) (F.map p₁) (F.map p₂)
  refine ⟨F.preimage (j.hom ≫ t₀), ⟨F.map_injective ?_, F.map_injective ?_⟩,
    fun t ht => F.map_injective ?_⟩
  · rw [F.map_comp, F.map_preimage, ← Category.assoc, e₁]
  · rw [F.map_comp, F.map_preimage, ← Category.assoc, e₂]
  · rw [F.map_preimage, ← huniq (j.inv ≫ F.map t)
      ⟨by rw [Category.assoc, j.hom_inv_id_assoc, ← F.map_comp, ht.1],
        by rw [Category.assoc, j.hom_inv_id_assoc, ← F.map_comp, ht.2]⟩, j.hom_inv_id_assoc]

end CategoryTheory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  {Y : Prestack k}

include hT in
/-- **Two affines smooth over a prestack have a coproduct among dg points, smooth over both.** -/
theorem exists_coproduct_smoothPoints (x y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ (d : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a : Edge x d) (b : Edge y d),
      ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj x.1 ⟶ hoObj z)
        (p₂ : hoObj y.1 ⟶ hoObj z),
        ∃! t : hoObj d.1 ⟶ hoObj z,
          edgeClass (a.map (smoothPoints Y).ι) ≫ t = p₁ ∧
            edgeClass (b.map (smoothPoints Y).ι) ≫ t = p₂ := by
  have := animatedAlgebras.quasicategory k
  have := (Y.property : leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have hte : InfinityCat.IsEquivalence (dgPoints.point Y) := isEquivalence_dgPoints_fst hT Y
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) := hte.1
  have := isEquivalence_hoFunctor_map hte
  let P := (hoFunctor.map (dgPoints.point Y)).toFunctor
  obtain ⟨ι₁, hι₁, e₁⟩ := exists_slice_vertex ((dgPoints.point Y).app _ x.1)
  obtain ⟨ι₂, hι₂, e₂⟩ := exists_slice_vertex ((dgPoints.point Y).app _ y.1)
  obtain ⟨c, a₁, b₁, -, hc, hcop⟩ := IsAffineMorphismWith.exists_coproduct isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge Y.property (altSlice.leftFibrations_forget _)
    (altSlice.leftFibrations_forget _) (isSmoothPoint_of_mem_smoothPoints x)
    (isSmoothPoint_of_mem_smoothPoints y) hι₁ hι₂
  obtain ⟨w, j, hj⟩ := hte.exists_invertible_edge_to c
  obtain ⟨j', hjj', hj'j⟩ := (isInvertibleEdge_iff_isIso_class j).1 hj
  let a₀ : Edge ((dgPoints.point Y).app _ x.1) c := a₁.ofEq e₁ rfl
  let b₀ : Edge ((dgPoints.point Y).app _ y.1) c := b₁.ofEq e₂ rfl
  have hcop' : ∀ (z : Y.points _⦋0⦌) (p₁ : hoObj ((dgPoints.point Y).app _ x.1) ⟶ hoObj z)
      (p₂ : hoObj ((dgPoints.point Y).app _ y.1) ⟶ hoObj z),
      ∃! t, edgeClass a₀ ≫ t = p₁ ∧ edgeClass b₀ ≫ t = p₂ := by
    intro z p₁ p₂
    have key : ∀ {v v' z' : Y.points _⦋0⦌} (e : v = v') (f : Edge v z') (t : hoObj z' ⟶ hoObj z)
        (p : hoObj v' ⟶ hoObj z), edgeClass (f.ofEq e rfl) ≫ t = p ↔
          edgeClass f ≫ t = eqToHom (congrArg hoObj e) ≫ p := by
      rintro v _ z' rfl f t p
      rw [eqToHom_refl, Category.id_comp]
      exact Iff.rfl
    exact (existsUnique_congr fun t => and_congr (key e₁ a₁ t p₁) (key e₂ b₁ t p₂)).2
      (hcop z _ _)
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1}))
    (P.preimage (X := hoObj x.1) (Y := hoObj w) (edgeClass a₀ ≫ j'))
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (dgPoints Y : SSet.{u + 1}))
    (P.preimage (X := hoObj y.1) (Y := hoObj w) (edgeClass b₀ ≫ j'))
  have hPa : P.map (edgeClass a) = edgeClass a₀ ≫ j' :=
    (congrArg P.map ha).trans (P.map_preimage _)
  have hPb : P.map (edgeClass b) = edgeClass b₀ ≫ j' :=
    (congrArg P.map hb).trans (P.map_preimage _)
  have hcopw : ∀ (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (p₁ : hoObj x.1 ⟶ hoObj z)
      (p₂ : hoObj y.1 ⟶ hoObj z), ∃! t, edgeClass a ≫ t = p₁ ∧ edgeClass b ≫ t = p₂ :=
    fun z => existsUnique_of_fullyFaithful P (edgeClass a) (edgeClass b)
      (⟨edgeClass j, j', hjj', hj'j⟩ : P.obj (hoObj w) ≅ hoObj c)
      ((congrArg (· ≫ edgeClass j) hPa).trans ((Category.assoc _ _ _).trans
        ((congrArg (edgeClass a₀ ≫ ·) hj'j).trans (Category.comp_id _))))
      ((congrArg (· ≫ edgeClass j) hPb).trans ((Category.assoc _ _ _).trans
        ((congrArg (edgeClass b₀ ≫ ·) hj'j).trans (Category.comp_id _))))
      (fun z => hcop' z.as.as) (hoObj z)
  obtain ⟨hw, hbs⟩ := isSmoothPoint_coproduct hT (isSmoothPoint_of_mem_smoothPoints x)
    (isSmoothPoint_of_mem_smoothPoints y) a b hcopw
  obtain ⟨-, has⟩ := isSmoothPoint_coproduct hT (isSmoothPoint_of_mem_smoothPoints y)
    (isSmoothPoint_of_mem_smoothPoints x) b a fun z p₂ p₁ =>
      (existsUnique_congr fun _ => and_comm).1 (hcopw z p₁ p₂)
  let d : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ := ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩
  obtain ⟨a', ha'⟩ := exists_smoothPoints_edge (y := x) (z := d) a has
  obtain ⟨b', hb'⟩ := exists_smoothPoints_edge (y := y) (z := d) b hbs
  have ea : edgeClass (a'.map (smoothPoints Y).ι) = edgeClass a :=
    congrArg edgeClass (SSet.Edge.ext ha')
  have eb : edgeClass (b'.map (smoothPoints Y).ι) = edgeClass b :=
    congrArg edgeClass (SSet.Edge.ext hb')
  exact ⟨d, a', b', fun z p₁ p₂ => (existsUnique_congr fun t => by rw [ea, eb]; exact Iff.rfl).2
    (hcopw z p₁ p₂)⟩

end DerivedGeometry.Prestack
