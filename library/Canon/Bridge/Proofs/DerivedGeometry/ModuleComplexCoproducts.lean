import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.ModuleComplexesHeart
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Vanishing
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.NerveDiscreteCofan

/-!
# Coproducts of modules as connective complexes

Over a field the complexes of modules are an equivalence onto the discrete connective complexes,
and these are closed under direct sums among the modules over the ground ring.  So a direct sum
of modules goes to a coproduct of connective complexes.

## Main results

* `DerivedGeometry.quasicategory_connectiveComplexes`
* `DerivedGeometry.exists_isColimitCocone_discreteComplexes`
* `DerivedGeometry.isColimitCocone_moduleComplexes_of_discrete`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- The connective complexes are the full subcategory of the modules over the ground ring on the
objects without homology in negative degrees. -/
theorem exists_iso_connectiveComplexes :
    ∃ e : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ≅
        (InfinityCat.fullSubcomplex (moduleCategory (groundSemifree k))
          {x | ∀ a, ∀ i : ℤ, i < 0 →
            ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ x)).obj
              a).toDGModule.HomologyVanishes i} : SSet.{u + 1}),
      e.hom ≫ (InfinityCat.fullSubcomplex (moduleCategory (groundSemifree k)) _).ι =
        connectiveToModules k := by
  let c : (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex (moduleCategory (groundSemifree k))
        {x | ∀ a, ∀ i : ℤ, i < 0 →
          ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ x)).obj
            a).toDGModule.HomologyVanishes i} : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (connectiveToModules k) (range_le_fullSubcomplex _ fun v =>
      (vertex_mem_fullSubcomplex_iff _).1 v.1.2)
  have : ∀ d, IsIso (c.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun x y h => Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun w => w.1.1.1) h :))),
      fun z => ⟨⟨⟨z.1.1, fun v => z.2 v⟩, z.1.2⟩, rfl⟩⟩
  have : IsIso c := NatIso.isIso_of_isIso_app c
  exact ⟨asIso c, rfl⟩

/-- The connective complexes form a quasicategory. -/
theorem quasicategory_connectiveComplexes :
    Quasicategory (InfinityCat.underlying (connectiveVectProj k) : SSet.{u + 1}) := by
  obtain ⟨e, -⟩ := exists_iso_connectiveComplexes k
  have := quasicategory_moduleCategory (groundSemifree k)
  have := InfinityCat.quasicategory_fullSubcomplex (X := moduleCategory (groundSemifree k))
    {x | ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ x)).obj
      a).toDGModule.HomologyVanishes i}
  exact quasicategory_of_iso e.symm

/-- A small family of discrete connective complexes has a discrete coproduct. -/
theorem exists_isColimitCocone_discreteComplexes (J : Type (u + 1)) [Small.{u} J]
    (p : DiscreteDiagram.sset J ⟶ InfinityCat.underlying (connectiveVectProj k))
    (hp : ∀ j, p.app (op ⦋0⦌) j ∈ discreteConnectiveComplexes k) :
    ∃ h x, ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ discreteConnectiveComplexes k := by
  let R := groundSemifree k
  have := quasicategory_moduleCategory R
  obtain ⟨e, he⟩ := exists_iso_connectiveComplexes k
  let s : IsColimit (Cofan.mk (DiscreteDiagram.sset J)
      fun j : J => (SSet.const j : (Δ[0] : SSet.{u + 1}) ⟶ DiscreteDiagram.sset J)) :=
    Cofan.IsColimit.mk _ (fun t => DiscreteDiagram.hom fun j => SSet.yonedaEquiv (t.inj j))
      (fun t j => by
        refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
        refine Eq.trans (congrArg _ (yonedaEquiv_const (X := DiscreteDiagram.sset J) j)) ?_
        exact DiscreteDiagram.hom_app_zero _ j)
      fun t g hg => DiscreteDiagram.hom_ext fun j => by
        rw [DiscreteDiagram.hom_app_zero, ← hg j]
        refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
        exact congrArg (fun x => g.app (op ⦋0⦌) x)
          (yonedaEquiv_const (X := DiscreteDiagram.sset J) j).symm
  let i : DiscreteDiagram.sset J ≅ (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) :=
    s.coconePointUniqueUpToIso (colimit.isColimit _)
  obtain ⟨c, hc, hcP⟩ := exists_isStronglyInitial_moduleCategory_discrete_of R J
    (i.inv ≫ p ≫ connectiveToModules k)
    (fun M => ∀ n : ℤ, n ≠ 0 → M.toDGModule.HomologyVanishes n)
    (fun X hX n hn => SemifreeModule.homologyVanishes_sigma X fun a => hX a n hn)
    fun v n hn => (forall_tupleOf_iff _ n).1 fun a => hp (i.inv.app _ v) a n hn
  obtain ⟨g, x, hg₀, hg₁, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  have hg := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf g x hg₀ hg₁).2 hc
  have hx : x ∈ heartObjects R := fun a n hn => by
    refine (forall_tupleOf_iff x n).2 ?_ a
    have hx' : (altSlice.forget _).app _ (altSlice.coconeVertexOf g x hg₀ hg₁) = x :=
      SSet.yonedaEquiv_const x
    exact (congrArg (fun y => (moduleOf R y).toDGModule.HomologyVanishes n) hx') ▸ hcP n hn
  have hh := hg.iso_comp i
  let g' := (i.hom ▷ Δ[1]) ≫ g
  have hg₀' : ι₀ ≫ g' = p ≫ connectiveToModules k := by
    rw [ι₀_comp_assoc, hg₀, Iso.hom_inv_id_assoc]
  have hg₁' : ι₁ ≫ g' = SSet.const x := hh.1
  let Q : Set ((moduleCategory R) _⦋0⦌) := {x | ∀ a, ∀ n : ℤ, n < 0 →
    ((tupleOf ((moduleCategoryIncl R).app _ x)).obj a).toDGModule.HomologyVanishes n}
  have hxQ : x ∈ Q := fun a n hn => hx a n hn.ne
  have hgQ : ∀ v, g'.app _ v ∈ Q := by
    rintro ⟨j, t⟩
    obtain ⟨b, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases b
    · refine Set.mem_of_eq_of_mem
        (congrArg (fun φ => φ.app (op ⦋0⦌) j) hg₀') fun a n hn => ?_
      exact hp j a n hn.ne
    · exact Set.mem_of_eq_of_mem ((congrArg (fun φ => φ.app (op ⦋0⦌) j) hg₁').trans
        (SSet.const_app_vertex _ _)) hxQ
  let h : DiscreteDiagram.sset J ⊗ Δ[1] ⟶
      (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) :=
    SSet.Subcomplex.lift g' (range_le_fullSubcomplex _ hgQ)
  let x' : (InfinityCat.fullSubcomplex (moduleCategory R) Q : SSet.{u + 1}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxQ⟩
  have h' := (isColimitCocone_of_comp_fullSubcomplex_ι h x' hh).comp_iso e.symm
  refine ⟨_, _, ?_, h', ?_⟩
  · rw [← cancel_mono e.hom, ← cancel_mono (InfinityCat.fullSubcomplex (moduleCategory R) Q).ι]
    simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id_assoc]
    exact ((congrArg (ι₀ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans hg₀').trans
      (congrArg (p ≫ ·) he).symm
  · change (connectiveToModules k).app _ (e.inv.app _ x') ∈ heartObjects R
    refine Set.mem_of_eq_of_mem ?_ hx
    rw [← he]
    exact congrArg Subtype.val (Iso.inv_hom_id_app_apply e _ x')

variable {k}

/-- **Direct sums of modules are coproducts of connective complexes.** -/
theorem isColimitCocone_moduleComplexes_of_discrete [CharZero k] {L : Type (u + 1)}
    [Category.{0} L] [Small.{u} L] (hL : ∀ {a b : L} (f : a ⟶ b), ∃ h : a = b, f = eqToHom h)
    {F : L ⥤ ModuleCat.{u} k} {Y : ModuleCat.{u} k} (c : F ⟶ (Functor.const L).obj Y)
    (hc : IsColimit (Cocone.mk Y c)) :
    IsColimitCocone (transformationHomotopy (moduleComplexes k) c)
      ((moduleComplexes k).app (op ⦋0⦌) (nerveEquiv.symm Y)) := by
  have := quasicategory_connectiveComplexes k
  obtain ⟨m, hm, he⟩ := exists_isEquivalence_discreteComplexes k
  exact isColimitCocone_transformationHomotopy_of_discrete hL he hm c hc
    (exists_isColimitCocone_discreteComplexes k L)

end DerivedGeometry

end
