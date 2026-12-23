import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeHomology
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Colimits of complexes without homology in low degrees

In the derived infinity-category of a Grothendieck abelian category the objects without homology
below a given degree are closed under small colimits, so the full subcategory they span is
cocomplete.

## Main results

* `InfinityCat.apex_mem_derivedGE`: the closure.
* `InfinityCat.isCocomplete_derivedGE`: the cocompleteness.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory

noncomputable section

namespace InfinityCat

open EnrichedDGCategory DGNerve

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  {K : SSet.{max u v}}

/-- **A small colimit of objects without homology below a degree has none.** -/
theorem apex_mem_derivedGE (hK : ∀ n, Small.{w} (K.obj n)) (n : ℤ)
    {h : K ⊗ Δ[1] ⟶ derivedInfinityCategory A} {x : (derivedInfinityCategory A) _⦋0⦌}
    (hh : IsColimitCocone h x) (hp : ∀ κ, (ι₀ ≫ h).app _ κ ∈ derivedGE A n) :
    x ∈ derivedGE A n := by
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  have : ∀ a : ℕ, Small.{w} (K.obj (op ⦋a⦌)) := fun a => hK _
  have := hasCoproductsOfShape_of_small.{w} (A := A) (Σ a : ℕ, K.nonDegenerate a)
  let q := (ι₀ ≫ h) ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  obtain ⟨h', y, i, h₀, hh', hmono, hqi⟩ :=
    exists_isColimitCocone_derived_diagramComplex.{w} (ι₀ ≫ h)
  obtain ⟨c, hc, -⟩ := DiagramComplex.exists_isUniversal q
  obtain ⟨f, hf⟩ := hh'.exists_isInvertibleEdge hh h₀
  refine mem_derivedGE_of_iso ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class f).1 hf)⟩
    fun j hj => ?_
  have hT : IsZero ((DiagramComplex.diagramComplex q).homology j) := by
    refine IsZero.of_iso (FilteredHomology.isZero_homology_of_isUniversal_of_le.{w}
      (P := Set.univ) hc (fun _ _ => trivial) (-j) fun a l i hi => ?_)
        (homologyReindexIso _ (-j) j (neg_neg j)).symm
    obtain ⟨l₀, hl₀⟩ : ∃ l₀ : K _⦋0⦌, (c.simplex l).obj 0 = derivedUnderlying A ((ι₀ ≫ h).app _ l₀) :=
      ⟨K.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op l,
        (congrFun (congrArg Simplex.obj (c.map_castSucc l)) 0).trans
          (congrArg (fun z : Simplex ℤ (ChainComplex A ℤ) 0 => z.obj 0)
            (NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op l)).symm⟩
    refine IsZero.of_iso (hp l₀ (-i) (by omega))
      (homologyReindexIso _ i (-i) rfl ≪≫ eqToIso ?_)
    rw [hl₀]
  exact hT.of_iso (asIso (HomologicalComplex.homologyMap i j)).symm

variable (A) in
/-- The full subcategory of the objects without homology below a degree is cocomplete. -/
theorem isCocomplete_derivedGE (n : ℤ) :
    SSet.IsCocomplete.{w}
      (fullSubcomplex (derivedInfinityCategory A) (derivedGE A n) : SSet.{max u v}) := by
  intro K hK p
  have : Quasicategory (derivedInfinityCategory A) := quasicategory_derivedInfinityCategory A
  obtain ⟨h, x, h₀, hh⟩ := exists_isColimitCocone_derived_of_small hK
    (p ≫ (fullSubcomplex (derivedInfinityCategory A) (derivedGE A n)).ι)
  have hP : x ∈ derivedGE A n := apex_mem_derivedGE hK n hh fun κ => by
    rw [h₀]
    exact (vertex_mem_fullSubcomplex_iff _).1 (p.app _ κ).2
  have hx : ι₁ ≫ h = const x := hh.1
  have hrange : ∀ a, h.app _ a ∈ derivedGE A n := by
    rintro ⟨κ, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : K ⟶ derivedInfinityCategory A ↦ φ.app (op ⦋0⦌) κ) h₀).symm ▸
        (vertex_mem_fullSubcomplex_iff _).1 (p.app _ κ).2
    · exact (congrArg (fun φ : K ⟶ derivedInfinityCategory A ↦ φ.app (op ⦋0⦌) κ) hx).symm ▸ hP
  let h' := Subcomplex.lift h (range_le_fullSubcomplex h hrange)
  let x' : (fullSubcomplex (derivedInfinityCategory A) (derivedGE A n) : SSet.{max u v}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hP⟩
  have hh'' : IsColimitCocone h' x' := isColimitCocone_of_comp_fullSubcomplex_ι h' x'
    (by rw [Subcomplex.lift_ι]; exact hh)
  obtain ⟨c, hc, hcx⟩ := exists_coconeCylinder_eq (p := p) h' x'
    (by rw [← cancel_mono (fullSubcomplex (derivedInfinityCategory A) (derivedGE A n)).ι,
      Category.assoc, Subcomplex.lift_ι, h₀]) hh''.1
  exact ⟨c, IsColimitCocone.sset (by rwa [hc, hcx])⟩

end InfinityCat

end
