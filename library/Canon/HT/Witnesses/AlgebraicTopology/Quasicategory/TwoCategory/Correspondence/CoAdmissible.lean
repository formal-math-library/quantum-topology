import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible.Sanity
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Limits AlgebraicGeometry Opposite CategoryTheory.Prod

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible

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
§5.1.3): `adm ∩ co-adm` consists of open and closed immersions, which are monomorphisms.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.1.3 (read in `Scheme`, not `Sch^aft`). -/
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

/-- The grid on `[1]ᵒᵖ × [0]ᵒᵖ` whose map in `i` is `D(2) → Spec ℤ`. -/
noncomputable def invertTwoGrid : (Fin (1 + 1))ᵒᵖ × (Fin (0 + 1))ᵒᵖ ⥤ Scheme.{0} :=
  CategoryTheory.Prod.fst _ _ ⋙ (ComposableArrows.mk₁ invertTwo.op).leftOp

/-- The grid `D(2) → Spec ℤ` is an object of bidegree `{1,0}` in the source's category of grids
for open immersions over proper maps (the predicate `schOpen.IsDefGridVert`): its map in `i` is
the open immersion, and its maps in `j` are identities.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1 (with the class of §5.1.3). -/
theorem d2Grid : schOpen.IsDefGridVert invertTwoGrid where
  adm_mem {x y} a h := by
    obtain ⟨x₁, x₂⟩ := x
    obtain ⟨y₁, y₂⟩ := y
    obtain rfl : x₁ = y₁ := h
    show IsProper ((ComposableArrows.mk₁ invertTwo.op).leftOp.map a.1)
    rw [show a.1 = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      CategoryTheory.Functor.map_id]
    infer_instance
  coAdm_mem {x y} a _ := by
    obtain ⟨⟨i⟩, _⟩ := x
    obtain ⟨⟨j⟩, _⟩ := y
    show IsOpenImmersion ((ComposableArrows.mk₁ invertTwo.op).leftOp.map a.1)
    have hji : j ≤ i := leOfHom a.1.unop
    fin_cases i <;> fin_cases j
    · rw [show a.1 = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
        CategoryTheory.Functor.map_id]
      infer_instance
    · exact absurd hji (by decide)
    · exact (inferInstance : IsOpenImmersion invertTwo)
    · rw [show a.1 = 𝟙 _ from Quiver.Hom.unop_inj (Subsingleton.elim _ _),
        CategoryTheory.Functor.map_id]
      infer_instance

/-- `2` is a unit in `𝔽₃`. -/
theorem isUnit_two_zmod3 : IsUnit ((Int.castRingHom (ZMod 3)) 2) :=
  ⟨⟨2, 2, by decide, by decide⟩, by rw [map_ofNat]⟩

/-- The closed point `Spec 𝔽₃ → D(2) = Spec ℤ[1/2]` (`2` is invertible in `𝔽₃`). -/
noncomputable def f3ToD2 :
    Spec (CommRingCat.of (ZMod 3)) ⟶ Spec (CommRingCat.of (Localization.Away (2 : ℤ))) :=
  Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift (2 : ℤ) isUnit_two_zmod3))

/-- The closed point `Spec 𝔽₃ → Spec ℤ`. -/
noncomputable def f3ToZ : Spec (CommRingCat.of (ZMod 3)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 3)))

instance : IsClosedImmersion f3ToZ :=
  IsClosedImmersion.spec_of_surjective _ (ZMod.intCast_surjective (n := 3))

instance : IsClosedImmersion f3ToD2 :=
  IsClosedImmersion.spec_of_surjective _ fun (z : ZMod 3) => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨algebraMap ℤ _ n,
      (IsLocalization.Away.lift_eq (2 : ℤ) isUnit_two_zmod3 n).trans (eq_intCast _ n)⟩

theorem f3ToD2_invertTwo : f3ToD2 ≫ invertTwo = f3ToZ := by
  rw [f3ToD2, invertTwo, f3ToZ, ← Spec.map_comp]
  congr 1
  ext1
  exact RingHom.ext_int _ _

/-- The square `Spec 𝔽₃ = Spec 𝔽₃` over `D(2) ↪ Spec ℤ` as a functor on `[1] × [1]`: the first
coordinate goes from the fibre over `Spec 𝔽₃` to `Spec ℤ` (closed immersions), the second is the
row (`𝟙` over `𝔽₃`, the open immersion `D(2) ↪ Spec ℤ` over `ℤ`). It is Cartesian. -/
noncomputable def f3Square : Fin 2 × Fin 2 ⥤ Scheme.{0} :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁
    (𝟙 (Spec (CommRingCat.of (ZMod 3))))) (G := ComposableArrows.mk₁ invertTwo) f3ToD2 f3ToZ
    ((Category.id_comp _).trans f3ToD2_invertTwo.symm)))

/-- The maps of `f3Square` in the second coordinate are open immersions, those in the first
coordinate proper. -/
theorem f3Square_map_mem {p q : Fin 2 × Fin 2} (u : p ⟶ q) :
    (p.1 = q.1 → IsOpenImmersion (f3Square.map u)) ∧ (p.2 = q.2 → IsProper (f3Square.map u)) := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  obtain ⟨u₁, u₂⟩ := u
  have hi : i ≤ i' := leOfHom u₁
  have hj : j ≤ j' := leOfHom u₂
  change (i = i' → IsOpenImmersion (_ ≫ _)) ∧ (j = j' → IsProper (_ ≫ _))
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
  all_goals first
    | exact absurd hi (by decide)
    | exact absurd hj (by decide)
    | skip
  all_goals
    rw [show u₁ = homOfLE hi from Subsingleton.elim _ _, show u₂ = homOfLE hj from
      Subsingleton.elim _ _]
    refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals first
    | exact absurd h (by decide)
    | skip
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, homOfLE_refl, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  all_goals first
    | infer_instance
    | exact (inferInstance : IsProper (𝟙 _ ≫ 𝟙 _))
    | exact (inferInstance : IsOpenImmersion (𝟙 _ ≫ 𝟙 _))
    | exact (inferInstance : IsOpenImmersion (𝟙 (Spec (CommRingCat.of ℤ)) ≫ 𝟙 _))
    | exact (inferInstance : IsOpenImmersion
        (𝟙 (Spec (CommRingCat.of (Localization.Away (2 : ℤ)))) ≫ 𝟙 _))
    | exact (inferInstance : IsOpenImmersion invertTwo)
    | exact (inferInstance : IsOpenImmersion (𝟙 (Spec (CommRingCat.of (ZMod 3)))))
    | exact (inferInstance : IsProper f3ToD2)
    | exact (inferInstance : IsProper f3ToZ)

/-- The factorization diagram on `[1] × ([1]ᵒᵖ × [1]ᵒᵖ)_{≥dgnl}` whose row `i = 1` is
`D(2) ↪ Spec ℤ = Spec ℤ` and whose row `i = 0` is its base change `Spec 𝔽₃ = Spec 𝔽₃ = Spec 𝔽₃`
along the closed point `Spec 𝔽₃ → Spec ℤ`. -/
noncomputable def f3Factor : Fin (1 + 1) × FactorShape 1 ⥤ Scheme.{0} :=
  (𝟭 (Fin 2)).prod CategoryTheory.CoAdmissibleSanity.jShape ⋙ f3Square

/-- An object of `Factor_{1,1}(Sch)` for the open immersions over the proper maps (GR vol. I,
Ch. 7, §5.4.1 with the class of §5.1.3): `m = 1`, the maps in `i` are the closed immersions
`Spec 𝔽₃ → D(2)` and `Spec 𝔽₃ → Spec ℤ`, and the co-admissible step `D(2) ↪ Spec ℤ` is an open
immersion that is not proper, so it lies outside `adm ∩ co-adm`; the `i`–`j` square is Cartesian.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.4.1 (with the class of §5.1.3). -/
theorem facDiag : schOpen.IsFactorDiagram f3Factor :=
  CategoryTheory.CoAdmissibleSanity.isFactorDiagram_of_adm schOpen f3Factor
    (fun a h => (f3Square_map_mem (a.1 ×ₘ
      CategoryTheory.CoAdmissibleSanity.jShape.map a.2)).2
      (congrArg (fun x : FactorShape 1 => x.obj.1.unop.rev) h))
    (fun a h _ => (f3Square_map_mem (a.1 ×ₘ
      CategoryTheory.CoAdmissibleSanity.jShape.map a.2)).1 h)
    (fun a _ h => (f3Square_map_mem (a.1 ×ₘ
      CategoryTheory.CoAdmissibleSanity.jShape.map a.2)).2
      (congrArg (fun j : (Fin 2)ᵒᵖ => j.unop.rev) h))

/-- The order reversal `[1]ᵒᵖ → [1]`, `i ↦ 1 - i`. -/
def revFin : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map a := homOfLE (Fin.rev_le_rev.2 (leOfHom a.unop))

/-- The grid on `[1]ᵒᵖ × [1]ᵒᵖ` with `c_{i,j} = f3Square (1 - j, 1 - i)`: its maps in `i` are the
rows of `f3Square` (open immersions), its maps in `j` the closed immersions out of `Spec 𝔽₃`. -/
noncomputable def f3GridDiagram : (Fin (1 + 1))ᵒᵖ × (Fin (1 + 1))ᵒᵖ ⥤ Scheme.{0} :=
  revFin.prod revFin ⋙ CategoryTheory.Prod.swap _ _ ⋙ f3Square

/-- The Cartesian square of `D(2) ↪ Spec ℤ` against `Spec 𝔽₃ → Spec ℤ` is an object of bidegree
`{1,1}` in the source's category of grids for the open immersions over the proper maps (the
predicate `schOpen.IsDefGridVert`): `m = n = 1`, its maps in `j` are the non-identity proper maps
`Spec 𝔽₃ → D(2)` and `Spec 𝔽₃ → Spec ℤ`, and its maps in `i` are the open immersions `𝟙` and
`D(2) ↪ Spec ℤ`.
See more: Gaitsgory–Rozenblyum, vol. I, Ch. 7, §5.6.1 (with the class of §5.1.3). -/
theorem f3Grid : schOpen.IsDefGridVert f3GridDiagram where
  adm_mem a h := (f3Square_map_mem (revFin.map a.2 ×ₘ revFin.map a.1)).2
    (congrArg (fun i : (Fin 2)ᵒᵖ => i.unop.rev) h)
  coAdm_mem a h := (f3Square_map_mem (revFin.map a.2 ×ₘ revFin.map a.1)).1
    (congrArg (fun i : (Fin 2)ᵒᵖ => i.unop.rev) h)

end HT.Witnesses.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence.CoAdmissible
