import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.GEClosure
import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.LegValues
import Canon.Lemmas.InfinityCat.DerivedCategory.SmallPieces
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.ArrowTransport
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed

/-!
# Compact objects of the derived infinity-category

Let the homology of the complexes of morphisms out of a complex commute with filtered universal
apexes, read in fibrant replacements of them.  Then an object of the derived infinity-category
with that complex is compact, and compact in a part without homology below a degree that contains
it.

See more: Lurie, *Higher algebra*, Proposition 1.3.5.21.

## Main results

* `InfinityCat.isCardinalCompact_derived_of_homologyCommutes`
* `InfinityCat.isCardinalCompact_derivedGE`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory
open CochainComplex.HomComplex (Cochain)

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- Homology out of a complex commutes with `κ`-filtered colimits: the classes at a fibrant
replacement of a filtered universal apex come from the diagram, and those that vanish there vanish
along an edge. -/
def HomologyCommutes (κ : Cardinal.{w}) (M : ChainComplex A ℤ) : Prop :=
  ∀ (K : SSet.{max u v}) (_ : ∀ n, Small.{w} (K.obj n)) (_ : SSet.IsCardinalFiltered.{w} κ K)
    (q : K ⟶ dgNerve ℤ (ChainComplex A ℤ))
    (_ : ∀ k : K _⦋0⦌, IsFibrantComplex A ((q.app _ k).obj 0)) (T : ChainComplex A ℤ)
    (c : TopCocone q T) (_ : c.IsUniversal Set.univ) (R : ChainComplex A ℤ)
    (_ : IsFibrantComplex A R) (e : reindexUp A T ⟶ reindexUp A R) (_ : QuasiIso e),
    (∀ (d : ℕ) (t : (hom (k := ℤ) M R).X (d : ℤ)),
      (∀ p, ((hom (k := ℤ) M R).d (d : ℤ) p).hom t = 0) →
      ∃ (l : K _⦋0⦌) (z : (hom (k := ℤ) M ((q.app _ l).obj 0)).X (d : ℤ)),
        (∀ p, ((hom (k := ℤ) M ((q.app _ l).obj 0)).d (d : ℤ) p).hom z = 0) ∧
        t - comp (k := ℤ) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
            (comp (k := ℤ) (Y := T) 0 0 ((0 : ℕ) : ℤ) (add_zero 0) (Cochain.ofHom e : Cochain _ _ 0)
              (c.vertexLeg l)) z ∈
          LinearMap.range ((hom (k := ℤ) M R).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom) ∧
    ∀ (d : ℕ) (l : K _⦋0⦌) (z : (hom (k := ℤ) M ((q.app _ l).obj 0)).X (d : ℤ)),
      (∀ p, ((hom (k := ℤ) M ((q.app _ l).obj 0)).d (d : ℤ) p).hom z = 0) →
      comp (k := ℤ) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
          (comp (k := ℤ) (Y := T) 0 0 ((0 : ℕ) : ℤ) (add_zero 0) (Cochain.ofHom e : Cochain _ _ 0)
            (c.vertexLeg l)) z ∈
        LinearMap.range ((hom (k := ℤ) M R).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom →
      ∃ (j : K _⦋0⦌) (f : SSet.Edge l j),
        comp (k := ℤ) ((0 : ℕ) : ℤ) (d : ℤ) (d : ℤ) (by omega)
            ((q.app _ f.edge).valueAt 0
              (i := 0) (j := 1) (U := (q.app _ l).obj 0) (V := (q.app _ j).obj 0)
              (congrArg (fun b : Simplex ℤ (ChainComplex A ℤ) 0 => b.obj 0) (f.map q).src_eq)
              (congrArg (fun b : Simplex ℤ (ChainComplex A ℤ) 0 => b.obj 0) (f.map q).tgt_eq)
              Fin.elim0) z ∈
          LinearMap.range
            ((hom (k := ℤ) M ((q.app _ j).obj 0)).d ((d + 1 : ℕ) : ℤ) (d : ℤ)).hom

/-- **Objects out of which homology commutes with filtered colimits are compact.** -/
theorem isCardinalCompact_derived_of_homologyCommutes
    [Quasicategory (derivedInfinityCategory A)] {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    (a : (derivedInfinityCategory A) _⦋0⦌) (H : HomologyCommutes κ (derivedUnderlying A a)) :
    SSet.IsCardinalCompact.{w} κ a := by
  have : Quasicategory (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
      {x | IsFibrantComplex A (x.obj 0)} : SSet.{max u v}) :=
    quasicategory_derivedInfinityCategory A
  refine Simplex.isCardinalCompact_of_homology hκ fun K hKs hK p c hc => ?_
  have hh := isColimitCocone_of_sset hc
  have : ∀ n : ℕ, Small.{w} (K.obj (op ⦋n⦌)) := fun n => hKs _
  have := hasCoproductsOfShape_of_small.{w} (A := A) (Σ n : ℕ, K.nonDegenerate n)
  let q := p ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  obtain ⟨c', hc', -⟩ := DiagramComplex.exists_isUniversal q
  obtain ⟨R, hR, i, hi, hqi⟩ : ∃ R, IsFibrantComplex A R ∧
      ∃ i : DiagramComplex.diagramComplex q ⟶ R, Mono i ∧ QuasiIso i := by
    obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
    exact ⟨_, (R.obj (DiagramComplex.diagramComplex q)).property, η.app _, (hη _).1, (hη _).2⟩
  obtain ⟨h', x, hh', h₀, hx, hleg⟩ := exists_isColimitCocone_derived_legValue (p := p) c'
    ⟨fun {V} _ => hc'.eq_zero (Set.mem_univ V), fun {V} _ => hc'.exists_comp_eq (Set.mem_univ V)⟩
    hR i
  subst hx
  have h₀' : ι₀ ≫ h' = ι₀ ≫ coconeCylinder c := h₀.trans (ι₀_coconeCylinder c).symm
  obtain ⟨hon, hinj⟩ := H K hKs hK q (fun l => (vertex_mem_fullSubcomplex_iff _).1 (p.app _ l).2)
    _ c' hc' _ hR _ ((quasiIso_cochainComplexEquivalence_functor_map_iff i).2 hqi)
  have key : ∀ l : K _⦋0⦌,
      Simplex.edgeArrow ((MapEdge.component h' h₀ hh'.1 l).ofEq rfl (const_app_vertex x l)) =
        comp (k := ℤ) (Y := DiagramComplex.diagramComplex q) 0 0 ((0 : ℕ) : ℤ) (add_zero 0)
          ((chainMapCycles A).map i).1 (c'.vertexLeg l) := fun l => by
    have e : HEq (Simplex.edgeArrow
        ((MapEdge.component h' h₀ hh'.1 l).ofEq rfl (const_app_vertex x l)))
        (Simplex.legValue h' hh'.1 l) := by
      subst h₀; rfl
    exact eq_of_heq (e.trans ((hleg l).trans (comp_heq (c'.obj_zero l) rfl rfl rfl rfl _ _
      HEq.rfl (c'.vertexLeg_heq l).symm)))
  refine ⟨Simplex.HomologyOntoApex.of_isColimitCocone hh hh' h₀' ?_,
    Simplex.HomologyEventuallyInjective.of_isColimitCocone hh hh' h₀' ?_⟩
  · rw [Simplex.homologyOntoApex_iff h₀ hh'.1]
    intro d t ht
    obtain ⟨l, z, hz, hw⟩ := hon d t ht
    exact ⟨l, z, hz, (key l).symm ▸ hw⟩
  · rw [Simplex.homologyEventuallyInjective_iff h₀ hh'.1]
    intro d l z hz hw
    exact hinj d l z hz ((key l) ▸ hw)

variable (A) in
/-- The objects without homology below a degree are closed under small colimits. -/
theorem isClosedUnderSmallColimits_derivedGE (n : ℤ) :
    IsClosedUnderSmallColimits.{w} (derivedInfinityCategory A) (derivedGE A n) :=
  fun K hK p c hp hc => apex_mem_derivedGE hK n (isColimitCocone_of_sset hc) fun l => by
    rw [ι₀_coconeCylinder]
    exact hp l

/-- An object without homology below a degree that is compact is compact among those objects. -/
theorem isCardinalCompact_derivedGE [Quasicategory (derivedInfinityCategory A)]
    {κ : Cardinal.{w}} {n : ℤ}
    (a : (fullSubcomplex (derivedInfinityCategory A) (derivedGE A n) : SSet.{max u v}) _⦋0⦌)
    (ha : SSet.IsCardinalCompact.{w} κ a.1) : SSet.IsCardinalCompact.{w} κ a :=
  (isClosedUnderSmallColimits_derivedGE A n).isCardinalCompact
    (isCocomplete_derivedInfinityCategory A) a ha

end InfinityCat

end
