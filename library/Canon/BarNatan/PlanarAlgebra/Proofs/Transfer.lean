/-
The planar algebra of formal complexes over categories equivalent to `Cob³/l`.
-/
import Canon.BarNatan.PlanarAlgebra.Proofs
import Canon.Lemmas.BarNatan.EmbeddedLocal.Transfer

/-!
# The planar algebra `Kob` over equivalent categories

For every number `k` of boundary points let a category `E k` be equivalent to the category `Cob³/l`
of smoothings and abstract cobordisms, and let the planar arc diagrams act on the categories `E k`
in accordance with these equivalences.  Then the formal complexes over the categories `E k` form a
planar algebra up to homotopy equivalence, and the Khovanov bracket, lifted to these categories, is
a morphism of planar algebras.

## Main results

* `RefinedNotions.exists_planarAlgebra_kob_of_isEquivalence`: the theorem for such categories.
-/

open CategoryTheory BarNatan

namespace RefinedNotions

universe u v w

/-- A planar algebra can be carried along bijections. -/
theorem exists_planarAlgebra_of_bijective {P : ℕ → Type u} {Q : ℕ → Type v} (A : PlanarAlgebraB Q)
    {Φ : ∀ k, P k → Q k} (hΦ : ∀ k, Function.Bijective (Φ k)) :
    ∃ A' : PlanarAlgebraB P, ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (x : ∀ i, P (ks i)), Φ k (A'.op D x) = A.op D fun i => Φ (ks i) (x i) := by
  let e k := Equiv.ofBijective (Φ k) (hΦ k)
  have he : ∀ k y, Φ k ((e k).symm y) = y := fun k => (e k).apply_symm_apply
  refine ⟨⟨fun {d ks k} D x => (e k).symm (A.op D fun i => Φ (ks i) (x i)), fun k D h x => ?_,
    fun {d ks k} D _ _ E F h x => ?_⟩, fun {d ks k} D x => he k _⟩
  · rw [A.op_radial k D h]
    exact (e k).symm_apply_apply x
  · simp only [he]
    exact congrArg (e k).symm (A.op_subst D E F h fun i j => Φ _ (x i j))

/-- A functor on a product is additive in each slot if it becomes so after a faithful additive
functor. -/
theorem isSlotAdditive_of_iso {ι : Type} [DecidableEq ι] {C D : ι → Type*}
    [∀ i, Category (C i)] [∀ i, Preadditive (C i)] [∀ i, Category (D i)] [∀ i, Preadditive (D i)]
    {C' D' : Type*} [Category C'] [Preadditive C'] [Category D'] [Preadditive D']
    {F : (∀ i, C i) ⥤ C'} {H : (∀ i, D i) ⥤ D'} {K : ∀ i, C i ⥤ D i} [∀ i, (K i).Additive]
    {G : C' ⥤ D'} [G.Additive] [G.Faithful] (hH : IsSlotAdditive H)
    (α : F ⋙ G ≅ Functor.pi K ⋙ H) : IsSlotAdditive F := by
  intro X Y f i g h
  let X' : ∀ j, D j := fun j => (K j).obj (X j)
  let Y' : ∀ j, D j := fun j => (K j).obj (Y j)
  let f' : ∀ j, X' j ⟶ Y' j := fun j => (K j).map (f j)
  obtain ⟨a, b, hab⟩ : ∃ (a : G.obj (F.obj X) ⟶ H.obj X') (b : H.obj Y' ⟶ G.obj (F.obj Y)),
      ∀ m : X ⟶ Y, G.map (F.map m) = a ≫ H.map ((Functor.pi K).map m) ≫ b :=
    ⟨α.hom.app X, α.inv.app Y, fun m =>
      ((Iso.eq_comp_inv (α.app Y)).2 (α.hom.naturality m)).trans (Category.assoc _ _ _)⟩
  have key : ∀ x : X i ⟶ Y i, G.map (F.map (Function.update f i x : X ⟶ Y)) =
      a ≫ H.map (Function.update f' i ((K i).map x) : X' ⟶ Y') ≫ b := fun x => by
    refine (hab _).trans (congrArg (fun m : X' ⟶ Y' => a ≫ H.map m ≫ b) (funext fun j => ?_))
    change (K j).map (Function.update f i x j) = Function.update f' i ((K i).map x) j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  refine G.map_injective ?_
  rw [G.map_add, key, key, key, (K i).map_add, hH X' Y' f' i, Preadditive.add_comp,
    Preadditive.comp_add]

variable {E : ℕ → Type w} [∀ k, Category.{0} (E k)] [∀ k, Preadditive (E k)]
  (G : ∀ k, E k ⥤ Cob3l k) [∀ k, (G k).Additive]

/-- The classes modulo homotopy of formal complexes over a category and over an equivalent one. -/
theorem bijective_quotient_komH (k : ℕ) [(G k).IsEquivalence] : Function.Bijective
    (Quotient.map (sa := isIsomorphicSetoid (KomH _)) (sb := isIsomorphicSetoid (KomH _))
      (fun K => ⟨(komMapMat (G k)).obj K.as⟩)
      fun _ _ h => nonempty_komH_iso_komMapMat (G k) h) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K⟩ ⟨L⟩ h
    exact Quotient.sound ((nonempty_komH_iso_iff_komMapMat (G k)).2 (Quotient.exact h))
  · rintro ⟨L⟩
    obtain ⟨K, ⟨e⟩⟩ := exists_komMapMat_iso (G k) L.as
    exact ⟨Quotient.mk _ ⟨K⟩, Quotient.sound ⟨(KomH.quotient _).mapIso e⟩⟩

/-- **The planar algebra `Kob` over equivalent categories.**  Let `F D` stand for any functor that
acts on the categories `E k` as a planar arc diagram `D` acts on the equivalent categories `Cob³/l`.
Then the operations of the functors `F D` on formal complexes respect homotopy equivalence, with
these operations the complexes over the categories `E k` form a planar algebra up to homotopy
equivalence, and the Khovanov bracket, lifted to complexes over the categories `E k`, is a morphism
of oriented planar algebras. -/
theorem exists_planarAlgebra_kob_of_isEquivalence [∀ k, (G k).IsEquivalence] :
    (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (F : (∀ i, E (ks i)) ⥤ E k), Nonempty (F ⋙ G k ≅
        Functor.pi (fun i => G (ks i)) ⋙ D.toArcDiagram.coblOp D.planar) →
      ∀ Ω Ω' : ∀ i, Kom (Mat_ (E (ks i))),
        (∀ i, Nonempty (Iso (C := KomH (Mat_ (E (ks i)))) ⟨Ω i⟩ ⟨Ω' i⟩)) →
        Nonempty (Iso (C := KomH (Mat_ (E k))) ⟨complexOperation F Ω⟩ ⟨complexOperation F Ω'⟩)) ∧
    ∃ B : PlanarAlgebraB fun k => Quotient (isIsomorphicSetoid (KomH (Mat_ (E k)))),
      (∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
        (F : (∀ i, E (ks i)) ⥤ E k), Nonempty (F ⋙ G k ≅
          Functor.pi (fun i => G (ks i)) ⋙ D.toArcDiagram.coblOp D.planar) →
        ∀ Ω : ∀ i, Kom (Mat_ (E (ks i))),
          B.op D (fun i => Quotient.mk _ ⟨Ω i⟩) = Quotient.mk _ ⟨complexOperation F Ω⟩) ∧
      ∃ Φ : ∀ s, OrientedTangle s →
          Quotient (isIsomorphicSetoid (KomH (Mat_ (E s.length)))),
        (∀ (s : List Bool) (T : OrientedTangleDiagram s)
          (lo : LinearOrder (Fin T.numCrossings))
          (so : LinearOrder (Fin T.numCrossings → Bool)) (K : Kom (Mat_ (E s.length))),
          Nonempty ((komMapMat (G s.length)).obj K ≅
            (toKob s.length).obj (khovanovBracket T lo so)) →
          Φ s (Quot.mk _ T) = Quotient.mk _ ⟨K⟩) ∧
        ∃ (C : OrientedPlanarAlgebra OrientedTangle)
          (B' : OrientedPlanarAlgebra fun s =>
            Quotient (isIsomorphicSetoid (KomH (Mat_ (E s.length))))),
          OrientedTangle.IsPlanarAlgebra C ∧ B.IsOrientedForm B' ∧ C.IsMorphism B' Φ := by
  have hadd : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (F : (∀ i, E (ks i)) ⥤ E k), Nonempty (F ⋙ G k ≅
        Functor.pi (fun i => G (ks i)) ⋙ D.toArcDiagram.coblOp D.planar) → IsSlotAdditive F :=
    fun D F ⟨α⟩ => isSlotAdditive_of_iso (D.toArcDiagram.isSlotAdditive_coblOp D.planar) α
  have hmap : ∀ {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
      (F : (∀ i, E (ks i)) ⥤ E k), Nonempty (F ⋙ G k ≅
        Functor.pi (fun i => G (ks i)) ⋙ D.toArcDiagram.coblOp D.planar) →
      ∀ Ω : ∀ i, Kom (Mat_ (E (ks i))), Nonempty ((komMapMat (G k)).obj (complexOperation F Ω) ≅
        D.complexOp fun i => (komMapMat (G (ks i))).obj (Ω i)) := fun D F h Ω =>
    h.elim fun α => nonempty_komMapMat_complexOperation_iso (hadd D F h)
      (D.toArcDiagram.isSlotAdditive_coblOp D.planar) _ _ α Ω
  obtain ⟨-, -, B₀, hB₀, Φ₀, hΦ₀, C, B₀', hC, hB₀', hΦC⟩ := exists_planarAlgebra_kob_proved
  obtain ⟨B, hB⟩ := exists_planarAlgebra_of_bijective B₀ fun k => bijective_quotient_komH G k
  refine ⟨fun D F h Ω Ω' hΩ =>
      (KomH.nonempty_iso_iff _ _).2 (nonempty_homotopyEquiv_complexOperation (hadd D F h) fun i =>
        Classical.choice ((KomH.nonempty_iso_iff _ _).1 (hΩ i))), B,
    fun {d ks k} D F h Ω => (bijective_quotient_komH G k).1 ((hB D _).trans ((hB₀ D _).trans
      (Quotient.sound ((hmap D F h Ω).map fun e => (KomH.quotient _).mapIso e.symm)))),
    fun s x => (Equiv.ofBijective _ (bijective_quotient_komH G s.length)).symm (Φ₀ s x),
    fun s T lo so K h => ?_, C, B.toOriented, hC, B.isOrientedForm_toOriented, fun D x => ?_⟩
  · refine (Equiv.symm_apply_eq _).2 ((hΦ₀ s T lo so).trans (Quotient.sound ?_))
    exact h.map fun e => (KomH.quotient _).mapIso e.symm
  · refine (Equiv.symm_apply_eq _).2
      ((hΦC D x).trans ((hB₀' D _).trans (Eq.trans ?_ (hB _ _).symm)))
    exact congrArg _ (funext fun i =>
      ((Equiv.ofBijective _ (bijective_quotient_komH G _)).apply_symm_apply _).symm)

end RefinedNotions
