import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Limits AlgebraicGeometry Opposite CategoryTheory.Prod

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster

/-- Schemes with all maps vertical and horizontal and the proper maps admissible. -/
abbrev schemeTriple : AdmissibleTriple Scheme.{0} where
  vert := ⊤
  horiz := ⊤
  adm := @IsProper
  adm_le_vert := le_top
  adm_le_horiz := le_top
  adm_isStableUnderBaseChangeAgainst_vert :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_isStableUnderBaseChangeAgainst_horiz :=
    (MorphismProperty.isStableUnderBaseChangeAgainst_top_iff _).2 IsProper.isStableUnderBaseChange
  adm_hasOfPostcompProperty := ⟨fun f g hg hfg => by
    have := hg; have := hfg; exact IsProper.of_comp f g⟩

/-- GR's co-admissible class of open immersions in schemes, over the proper maps (vol. I, Ch. 7,
§5.1.3): `adm ∩ co-adm` consists of open and closed immersions, which are monomorphisms. -/
def schOpen : CoAdmissibleClass schemeTriple where
  coAdm := @IsOpenImmersion
  coAdm_le_horiz := le_top
  horiz_hasOfPostcompProperty := ⟨fun _ _ _ _ => trivial⟩
  mono_of_adm_of_coAdm _ _ f hf := by
    have : IsOpenImmersion f := hf.2
    exact (inferInstance : Mono f)

/-- The open immersion `D(2) = Spec ℤ[1/2] → Spec ℤ`; it is not proper. -/
noncomputable def invertTwo :
    Spec (CommRingCat.of (Localization.Away (2 : ℤ))) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

instance : IsOpenImmersion invertTwo :=
  IsOpenImmersion.of_isLocalization (S := Localization.Away (2 : ℤ)) (2 : ℤ)

/-- The zero section `Spec ℤ → 𝔸¹_ℤ = Spec ℤ[x]`, `x ↦ 0`; a closed immersion. -/
noncomputable def zeroSection :
    Spec (CommRingCat.of ℤ) ⟶ Spec (CommRingCat.of (Polynomial ℤ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.constantCoeff (R := ℤ)))

instance : IsClosedImmersion zeroSection :=
  IsClosedImmersion.spec_of_surjective _ Polynomial.constantCoeff_surjective

/-- The square on `[1] × [1]` (coordinates `(p, q)`): the row `p = 0` is
`D(2) → 𝔸¹_ℤ` (the composite), the row `p = 1` is the zero section `Spec ℤ → 𝔸¹_ℤ`; the column
`q = 0` is `D(2) ↪ Spec ℤ`, the column `q = 1` is `𝟙 𝔸¹_ℤ`. -/
noncomputable def square : Fin 2 × Fin 2 ⥤ Scheme.{0} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (ComposableArrows.homMk₁
    (F := ComposableArrows.mk₁ (invertTwo ≫ zeroSection))
    (G := ComposableArrows.mk₁ zeroSection) invertTwo (𝟙 _) (Category.comp_id _).symm))

/-- On the region `q ≤ p`, the maps of `square` in `p` are open immersions and those in `q` are
proper. -/
theorem square_map_mem {p q : Fin 2 × Fin 2} (u : p ⟶ q) :
    (p.2 = q.2 → IsOpenImmersion (square.map u)) ∧
      (p.1 = q.1 → q.2 ≤ q.1 → IsProper (square.map u)) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  obtain ⟨u₁, u₂⟩ := u
  have hi : i ≤ i' := leOfHom u₁
  have hj : j ≤ j' := leOfHom u₂
  change (j = j' → IsOpenImmersion (_ ≫ _)) ∧ (i = i' → j' ≤ i' → IsProper (_ ≫ _))
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
  all_goals first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | skip
  all_goals
    rw [show u₁ = homOfLE hi from Subsingleton.elim _ _, show u₂ = homOfLE hj from
      Subsingleton.elim _ _]
    refine ⟨fun h => ?_, fun h h' => ?_⟩
  all_goals first
    | exact absurd h (by decide)
    | exact absurd h' (by decide)
    | skip
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, homOfLE_refl, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  all_goals try erw [Category.id_comp]
  all_goals try erw [Category.comp_id]
  all_goals first
    | infer_instance
    | exact (inferInstance : IsOpenImmersion invertTwo)
    | exact (inferInstance : IsProper zeroSection)
    | exact MorphismProperty.id_mem (@IsOpenImmersion) _
    | exact MorphismProperty.id_mem (@IsProper) _
    | apply MorphismProperty.id_mem
    | exact schemeTriple.adm.id_mem _

/-- The order reversal `[1]ᵒᵖ → [1]`, `i ↦ 1 - i`. -/
def revFin : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map a := homOfLE (Fin.rev_le_rev.2 (leOfHom a.unop))

/-- The diagram on `Q(1)ᵒᵖ`, `c_{i,j} = square (1 - i, 1 - j)`: `c_{1,1} = D(2)`,
`c_{0,1} = Spec ℤ`, `c_{0,0} = 𝔸¹_ℤ`. -/
noncomputable def diagOneDiagram : (Cluster.diag 1).OpShape ⥤ Scheme.{0} :=
  ObjectProperty.ι _ ⋙ revFin.prod revFin ⋙ square

/-- An object of `def^{Q(1)}_vert(Sch)` for the open immersions over the proper maps, on GR's
cluster `Q(1) = ([1] × [1])^{≥dgnl}` (vol. I, Ch. 7, §2.6.4): its map in `i` (for `j = 1`) is the
open immersion `D(2) ↪ Spec ℤ`, which is not proper, its map in `j` (for `i = 0`) the zero section
`Spec ℤ → 𝔸¹_ℤ`, a closed immersion that is not an isomorphism.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.3 (with the class of §5.1.3 and the cluster
of §2.6.4). -/
theorem diagOneGrid : schOpen.IsClusterDefGridVert (Cluster.diag 1) diagOneDiagram where
  adm_mem {_ y} a h := (square_map_mem (revFin.map a.hom.1 ×ₘ revFin.map a.hom.2)).2
    (congrArg (fun i : (Fin 2)ᵒᵖ => i.unop.rev) h) (Fin.rev_le_rev.2 y.property)
  coAdm_mem a h := (square_map_mem (revFin.map a.hom.1 ×ₘ revFin.map a.hom.2)).1
    (congrArg (fun j : (Fin 2)ᵒᵖ => j.unop.rev) h)

end HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.Cluster
