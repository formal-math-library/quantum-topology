import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ZeroMaps
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.SpectrumDiagrams
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.Algebra.Category.Grp.Zero

/-!
# The zero abelian group in spaces

Let `a` be an initial object of `K`.  Among the functors from `K` whose value at `a` is final, a
constant functor at a final object is initial: a map out of it is the choice of a point of the value
at `a`.  A functor that preserves finite products has a final value at a zero object.  So the
constant functor at a contractible space is both initial and final among the abelian groups in
spaces, the functors from the opposite of the category of lattices to spaces that preserve finite
products.

See more: Lurie, *Higher topos theory*, Proposition 4.3.2.15; Lurie, *Elliptic cohomology I*,
Section 1.2.

## Main results

* `ComplementaryLemmas.isStronglyInitial_of_eq_const`: constant functors at a final object are initial.
* `ComplementaryLemmas.isZeroVertex_abelianGroups`: the zero abelian group in spaces.
* `ComplementaryLemmas.isZeroVertex_functors_abelianGroups`: the constant functors at it.
* `ComplementaryLemmas.isZeroVertex_zeroMaps`: the zero maps start at zero objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace ComplementaryLemmas

variable {K E : SSet.{u}}

/-- **Constant functors at a final object are initial** among the functors whose value at a given
initial object is final. -/
theorem isStronglyInitial_of_eq_const [Quasicategory E] {a : K _⦋0⦌} (ha : IsStronglyInitial a)
    {P : Set (((ihom K).obj E) _⦋0⦌)}
    (hP : ∀ v ∈ P, IsStronglyFinal ((SSet.homOfVertex v).app _ a)) {t : E _⦋0⦌}
    {x : (InfinityCat.fullSubcomplex ((ihom K).obj E) P : SSet.{u}) _⦋0⦌}
    (hx : SSet.homOfVertex x.1 = SSet.const t) : IsStronglyInitial x := by
  intro n σ hσ
  let Q := InfinityCat.fullSubcomplex ((ihom K).obj E) P
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hD : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    simp [D, boundary_obj_eq_univ]
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex := D.preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift (A.ι ≫ snd _ _) (by
    rintro d _ ⟨w, rfl⟩
    exact w.2)
  have he : e ≫ D.ι = A.ι ≫ snd _ _ := Subcomplex.lift_ι _ _
  obtain ⟨H, hH₀, hH₁, -⟩ := ha.exists_contraction
  -- the values at the initial object are final
  let v := σ.app _ (boundaryVertex n (Fin.last (n + 1)))
  obtain ⟨τ, hτ⟩ := hP v.1 ((vertex_mem_fullSubcomplex_iff _).1 v.2) n (σ ≫ Q.ι ≫ SSet.evalAt E a)
    (evalAt_app_eq_homOfVertex_app v.1 a)
  have := CatTransfer.innerFibration_from E
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have key : ∀ r : Δ[1] ⟶ K, lift r (SSet.const (boundaryVertex n 0)) ≫
      MonoidalClosed.uncurry (σ ≫ Q.ι) = SSet.const t := fun r => by
    have h : (σ ≫ Q.ι).app _ (boundaryVertex n 0) = x.1 := congrArg Subtype.val hσ
    rw [← comp_const r t, ← hx, ← h,
      ← InfinityFoundations.homVertexEquiv_symm_eq_homOfVertex,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, comp_lift_assoc, comp_const, Category.comp_id]
  obtain ⟨l, hl, -, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from E) A
    (fun b => hD b.2)
    (lift (lift (snd _ _ ≫ A.ι ≫ fst _ _) (fst _ _) ≫ H) (snd _ _ ≫ e) ≫
      MonoidalClosed.uncurry (σ ≫ Q.ι))
    (snd _ _ ≫ τ) (stdSimplex.isTerminalObj₀.from _)
    (by
      have h₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = SSet.const a := hH₀
      have h : lift (A.ι ≫ fst _ _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H =
          SSet.const a := by
        rw [← comp_const (A.ι ≫ fst _ _) a, ← h₀, comp_lift_assoc, comp_const, Category.comp_id]
      rw [comp_lift_assoc, comp_lift_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst,
        Category.id_comp, Category.id_comp, h, ← reassoc_of% he, hτ, ← Category.assoc σ,
        comp_evalAt, comp_lift_assoc, comp_const, Category.comp_id])
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun m b _ hb => by
      have hy : e.app _ ⟨(K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b,
          hD _⟩ = boundaryVertex n 0 := Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => by
        obtain ⟨i, hi⟩ := not_not.1 hb 0
        exact le_antisymm (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
          (Fin.zero_le _))
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (show _ = SSet.const t from ?_)).mpr ?_
      · rw [comp_lift_assoc, lift_snd_assoc]
        exact (congrArg (fun r => lift _ r ≫ _)
          ((const_comp _ e).trans (congrArg SSet.const hy))).trans (key _)
      · rw [SSet.yonedaEquiv_const_one]
        exact isCoCartesianEdge_σ inferInstance _)
  let L : K ⊗ Δ[n + 1] ⟶ E := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l
  have hL : D.ι ≫ MonoidalClosed.curry L = σ ≫ Q.ι := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    let j : K ⊗ (D : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift (K ◁ D.ι) (by
      rintro d _ ⟨w, rfl⟩
      exact w.2.2)
    have hj : j ≫ A.ι = K ◁ D.ι := Subcomplex.lift_ι _ _
    have hje : j ≫ e = snd _ _ := by
      rw [← cancel_mono D.ι, Category.assoc, he, reassoc_of% hj, whiskerLeft_snd]
    have h₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = 𝟙 K := hH₁
    have h : lift (fst K (D : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H =
        fst _ _ := by
      have := fst K (D : SSet.{u}) ≫= h₁
      rwa [comp_lift_assoc, comp_const, Category.comp_id] at this
    rw [comp_lift_assoc, comp_const, Category.comp_id, ← hj, ← lift_whiskerLeft_assoc, hl,
      comp_lift_assoc, comp_lift_assoc, lift_snd_assoc, lift_snd_assoc, lift_fst, hje,
      reassoc_of% hj, whiskerLeft_fst, h, lift_fst_snd, Category.id_comp]
  have hLQ : Subcomplex.range (MonoidalClosed.curry L) ≤ Q := range_le_fullSubcomplex _ fun v => by
    have := congrArg (fun φ : (D : SSet.{u}) ⟶ (ihom K).obj E => φ.app _ ⟨v, hD v⟩) hL
    exact this ▸ (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ ⟨v, hD v⟩).2
  exact ⟨Subcomplex.lift _ hLQ, by rw [← cancel_mono Q.ι]; exact hL⟩

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

/-- **The zero abelian group in spaces**: the constant functor at a contractible space is a zero
object among the abelian groups in spaces. -/
theorem isZeroVertex_abelianGroups {t : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (ht : IsHomTerminal infinityCategoryOfSpaces.{u} t) {x : abelianGroups.{u} _⦋0⦌}
    (hx : SSet.homOfVertex x.1 = SSet.const t) : IsZeroVertex abelianGroups.{u} x := by
  have := quasicategory_abelianGroups.{u}
  let Z : AbLattice.{u} := ⟨AddCommGrpCat.of PUnit, 0, ⟨default⟩⟩
  have hZ : IsZeroVertex (nerve AbLattice.{u}ᵒᵖ) (nerveEquiv.symm (op Z)) :=
    (isZeroVertex_nerve_iff_isZero _).2 (IsZero.of_full_of_faithful_of_isZero
      (ObjectProperty.ι _) Z (AddCommGrpCat.isZero_of_subsingleton (.of PUnit))).op
  let P : Set (((ihom (nerve AbLattice.{u}ᵒᵖ)).obj infinityCategoryOfSpaces.{u}) _⦋0⦌) :=
    {v | SSet.PreservesFiniteProducts (SSet.homOfVertex v)}
  let y : (InfinityCat.fullSubcomplex _ P : SSet.{u + 1}) _⦋0⦌ := x
  have h₁ : IsStronglyInitial y := isStronglyInitial_of_eq_const
    (isStronglyInitial_of_isHomInitial hZ.1) (fun v hv => (isStronglyFinal_iff_isHomTerminal _).2
      (isHomTerminal_app_of_preservesFiniteProducts hv hZ.2)) hx
  have h₂ : IsStronglyFinal y := by
    refine isStronglyFinal_fullSubcomplex_of_app _ y fun a => ?_
    rw [hx, SSet.const_app_vertex]
    exact (isStronglyFinal_iff_isHomTerminal _).2 ht
  have h₃ : IsZeroVertex (InfinityCat.fullSubcomplex _ P : SSet.{u + 1}) y :=
    ⟨h₁.isHomInitial, (isStronglyFinal_iff_isHomTerminal y).1 h₂⟩
  exact h₃

/-- The constant functors at the zero abelian group in spaces are zero objects among the functors to
abelian groups in spaces. -/
theorem isZeroVertex_functors_abelianGroups {L : SSet.{u + 1}} {x : abelianGroups.{u} _⦋0⦌}
    (hx : IsZeroVertex abelianGroups.{u} x) :
    IsZeroVertex ((ihom L).obj abelianGroups.{u}) (SSet.diagramVertex (SSet.const x)) := by
  have := quasicategory_abelianGroups.{u}
  refine isZeroVertex_of_evalAt fun k => ?_
  rwa [evalAt_app_diagramVertex, SSet.const_app_vertex]

/-- The zero maps start at zero objects. -/
theorem isZeroVertex_zeroMaps (M : abelianGroups.{u} _⦋0⦌) :
    IsZeroVertex abelianGroups.{u} ((ι₀ ≫ zeroMaps.{u}).app _ M) := by
  let p : (abelianGroups.{u} ⊗ Δ[1]) _⦋0⦌ := ι₀.app _ M
  have e := homOfVertex_restrictAlong (nerveHomotopy fromZeroLattice.{u})
    (abelianGroupObjects infinityCategoryOfSpaces.{u}).ι p
  have h₀ : SSet.homOfVertex ((ι₀ ≫ zeroMaps.{u}).app _ M).1 = SSet.const _ :=
    e.trans (lift_const_fromZeroLattice _).1
  exact isZeroVertex_abelianGroups
    (isHomTerminal_app_zeroLattice ((vertex_mem_fullSubcomplex_iff_pred _ _).1 M.2)) h₀

end ComplementaryLemmas
