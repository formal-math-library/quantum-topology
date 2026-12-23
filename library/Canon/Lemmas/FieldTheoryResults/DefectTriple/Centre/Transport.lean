/-
Restriction of sections along a transport.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RelativeEnds
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionRestrictionLifts

/-!
# Restriction of sections along a transport

Let `H` be a homotopy on `W` from a map through `j : W₁ ⟶ W` to the identity that restricts to
`W₁` and to a simplicial subset `A` of `W`.  Restriction along `j` is an equivalence of the
sections of a coCartesian fibration that are `B` on `A` and send the components of `H` to
coCartesian edges: the inverse pushes forward along `H`, keeping `B` on `A`.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.relativeSections`: sections with prescribed restriction.
* `FieldTheoryResults.DefectTriple.exists_transport_isEquivalence`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open InfinityCat.LocalizationExistence (isInvertibleEdge_app)

variable {A W S V T : SSet.{u}}

/-- The sections of `q` over `v` with the property `P` that restrict to `B` along `m`. -/
abbrev relativeSections (q : V ⟶ S) (v : W ⟶ S) (P : (W ⟶ V) → Prop) (m : A ⟶ W) (B : A ⟶ V) :
    ((ihom W).obj V).Subcomplex :=
  fullSections q v {x | P ((homVertexEquiv W V).symm x)} ⊓
    fibre ((MonoidalClosed.pre m).app V) (homVertexEquiv A V B)

variable {q : V ⟶ S} {v : W ⟶ S} {P : (W ⟶ V) → Prop} {m : A ⟶ W} {B : A ⟶ V}

/-- The universal family of relative sections lies over `v`. -/
theorem uncurry_relativeSections_comp :
    uncurry (relativeSections q v P m B).ι ≫ q = fst _ _ ≫ v := by
  rw [← uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left :
    relativeSections q v P m B ≤ sections q v)), Subcomplex.homOfLE_ι]

/-- The universal family of relative sections is `B` on `A`. -/
theorem whiskerRight_uncurry_relativeSections :
    m ▷ _ ≫ uncurry (relativeSections q v P m B).ι = fst _ _ ≫ B := by
  rw [← SectionKan.uncurry_pre, ← Subcomplex.homOfLE_ι (inf_le_right :
    relativeSections q v P m B ≤ fibre ((MonoidalClosed.pre m).app V) _), Category.assoc,
    fibre_ι_comp, comp_const, ← Monadicity.curry_fst_eq_const, uncurry_curry]

/-- Each member of the universal family of relative sections is one. -/
theorem relativeSections_vertex (y : (relativeSections q v P m B : SSet.{u}) _⦋0⦌) :
    P (lift (𝟙 W) (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι) ∧
      (lift (𝟙 W) (SSet.const y) ≫ uncurry (relativeSections q v P m B).ι) ≫ q = v := by
  refine ⟨?_, ?_⟩
  · rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    exact (vertex_mem_fullSubcomplex_iff _).1 y.2.1.2
  · rw [Category.assoc, uncurry_relativeSections_comp, lift_fst_assoc, Category.id_comp]

/-- A family of relative sections. -/
theorem range_curry_le_relativeSections (f : W ⊗ T ⟶ V) (hv : f ≫ q = fst W T ≫ v)
    (hm : m ▷ T ≫ f = fst A T ≫ B) (hP : ∀ t, P (lift (𝟙 W) (SSet.const t) ≫ f)) :
    Subcomplex.range (curry f) ≤ relativeSections q v P m B := by
  refine le_inf (le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun t => ?_))
    (range_le_fibre _ _ _ ?_)
  · rw [← curry_natural_right, hv, Monadicity.curry_fst_eq_const]
  · change P _
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, uncurry_curry]
    exact hP t
  · rw [curry_pre_app, hm, Monadicity.curry_fst_eq_const]

/-- The product of a monomorphism with an object is a monomorphism. -/
theorem mono_whiskerRight [Mono m] (T : SSet.{u}) : Mono (m ▷ T) :=
  ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _
    (by
      rw [← cancel_mono m, Category.assoc, Category.assoc, ← whiskerRight_fst m T]
      exact congrArg (· ≫ fst W T) e)
    (by
      rw [← whiskerRight_snd m T]
      exact congrArg (· ≫ snd W T) e)⟩

/-- An edge of relative sections with invertible values is invertible. -/
theorem isInvertibleEdge_relativeSections [InnerFibration q] [Quasicategory S] [Mono m]
    (hB : B ≫ q = m ≫ v) (e : (relativeSections q v P m B : SSet.{u}) _⦋1⦌)
    (h : W ⊗ Δ[1] ⟶ V) (he : e.1 = yonedaEquiv (curry h)) (hh : IsInvertibleTransformation h) :
    IsInvertibleEdge (Edge.mk' e) := by
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hs : IsInvertibleEdge (Edge.mk' (X := (ihom W).obj V) e.1) := by
    obtain ⟨J⟩ := isInvertibleEdge_curry_of_components h fun k => by
      obtain ⟨J⟩ := (hh k).nonempty_invStruct
      exact ⟨J.ofEq rfl⟩
    exact CoreKan.isInvertibleEdge_of_invStruct (J.ofEq he.symm)
  have hdeg : ∀ {X Y : SSet.{u}} {f : X ⟶ Y} {y : Y _⦋0⦌} {x : X _⦋1⦌},
      x ∈ (fibre f y).obj (op ⦋1⦌) → f.app _ x = Y.σ 0 y := fun {X Y f y x} hx => by
    obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
    exact hφ.symm.trans (congrArg (fun ψ => Y.map (Quiver.Hom.op ψ) _)
      (Subsingleton.elim (α := (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _))
  obtain ⟨e₁, he₁, hi₁⟩ := exists_invertible_fibre_edge hs
    (s := homVertexEquiv W S v) (hdeg e.2.1.1)
  let e' : (fullSections q v {x | P ((homVertexEquiv W V).symm x)} : SSet.{u}) _⦋1⦌ :=
    ⟨e.1, e.2.1⟩
  have hi₂ : IsInvertibleEdge (Edge.mk' e') := isInvertibleEdge_inf_fullSubcomplex e'
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' e₁) (Subtype.ext he₁) hi₁)
  let r := SectionKan.restrict (q := q) (P := {x | P ((homVertexEquiv W V).symm x)})
    (Q := Set.univ) m (rfl : m ≫ v = m ≫ v) fun _ _ _ => trivial
  let R : (fullSections q v {x | P ((homVertexEquiv W V).symm x)} : SSet.{u}) ⟶ _ := r
  have : InnerFibration R :=
    innerFibration_restrict (B := (Set.univ : Set (((ihom A).obj V) _⦋0⦌))) m rfl
      fun _ _ _ => trivial
  let B₀ : (fullSections q (m ≫ v) (Set.univ : Set (((ihom A).obj V) _⦋0⦌)) : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv A V B, (vertex_mem_fibre_iff _ _ _).2
      ((homVertexEquiv A S).symm.injective (by
        rw [homVertexEquiv_symm_map_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hB])),
      (vertex_mem_fullSubcomplex_iff _).2 trivial⟩
  obtain ⟨e₂, he₂, hi₃⟩ := exists_invertible_fibre_edge (q := R) (s := B₀) hi₂
    (Subtype.ext (hdeg e.2.2))
  let φ : (fibre R B₀ : SSet.{u}) ⟶ (relativeSections q v P m B : SSet.{u}) :=
    Subcomplex.lift ((fibre R B₀).ι ≫ (fullSections q v _).ι) (le_inf (by
      rintro Δ _ ⟨y, rfl⟩
      exact y.1.2) (range_le_fibre _ _ _ (by
      rw [Category.assoc, ← SectionKan.restrict_ι (q := q) (Q := Set.univ) m
        (rfl : m ≫ v = m ≫ v) (fun _ _ _ => trivial), ← Category.assoc, fibre_ι_comp,
        const_comp]
      rfl)))
  obtain ⟨J⟩ := hi₃.nonempty_invStruct
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (φ.app _ e₂))
    (Subtype.ext (show e₂.1.1 = e.1 from congrArg Subtype.val he₂))
    (CoreKan.isInvertibleEdge_of_invStruct
      (isInvertibleEdge_app φ (e := e₂) ⟨J.ofEq rfl⟩).some)

/-- Relative sections of an inner fibration form a quasicategory. -/
theorem quasicategory_relativeSections [InnerFibration q] [Quasicategory S] :
    Quasicategory (relativeSections q v P m B : SSet.{u}) := by
  have h := quasicategory_fibre_inf_fibre_pre m m q (homVertexEquiv W S v) (homVertexEquiv A V B)
    (homVertexEquiv A V B)
  rw [inf_assoc, inf_idem] at h
  have e : relativeSections q v P m B = (fibre ((ihom W).map q) (homVertexEquiv W S v) ⊓
      fibre ((MonoidalClosed.pre m).app V) (homVertexEquiv A V B)) ⊓
      InfinityCat.fullSubcomplex _ {x | P ((homVertexEquiv W V).symm x)} := inf_right_comm _ _ _
  rw [e]
  exact quasicategory_inf_fullSubcomplex _ _

/-- Two families of relative sections that are the ends of two homotopies with coCartesian
components, with one start and one base, equal on `A`, are naturally equivalent. -/
theorem areNaturallyEquivalent_of_ends [Quasicategory S] (hq : IsCoCartesianFibration q) [Mono m]
    (hB : B ≫ q = m ≫ v) (F F' : T ⟶ (relativeSections q v P m B : SSet.{u}))
    (h h' : (W ⊗ T) ⊗ Δ[1] ⟶ V) (hhq : h' ≫ q = h ≫ q) (h₀ : ι₀ ≫ h' = ι₀ ≫ h)
    (hA : m ▷ T ▷ Δ[1] ≫ h' = m ▷ T ▷ Δ[1] ≫ h)
    (hh : ∀ k : (W ⊗ T) _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)))
    (hh' : ∀ k : (W ⊗ T) _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h')))
    (hF : ι₁ ≫ h = uncurry (F ≫ (relativeSections q v P m B).ι))
    (hF' : ι₁ ≫ h' = uncurry (F' ≫ (relativeSections q v P m B).ι)) :
    AreNaturallyEquivalent F F' := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  let Y := relativeSections q v P m B
  have := mono_whiskerRight (m := m) T
  obtain ⟨c, hc₀, hc₁, hcq, hcA, hcinv⟩ :=
    exists_invertible_between_ends_of_mono hq (m ▷ T) h h' hhq h₀ hA hh hh'
  let f : W ⊗ (T ⊗ Δ[1]) ⟶ V := (α_ W T Δ[1]).inv ≫ c
  have hFq : uncurry (F ≫ Y.ι) ≫ q = fst W T ≫ v := by
    rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp, whiskerLeft_fst_assoc]
  have hFA : m ▷ T ≫ uncurry (F ≫ Y.ι) = fst A T ≫ B := by
    rw [uncurry_natural_left, ← Category.assoc, ← whisker_exchange, Category.assoc,
      whiskerRight_uncurry_relativeSections, whiskerLeft_fst_assoc]
  have e₀ : W ◁ (ι₀ : T ⟶ T ⊗ Δ[1]) ≫ (α_ W T Δ[1]).inv = ι₀ := by
    ext d t <;> rfl
  have e₁ : W ◁ (ι₁ : T ⟶ T ⊗ Δ[1]) ≫ (α_ W T Δ[1]).inv = ι₁ := by
    ext d t <;> rfl
  have hend₀ : W ◁ ι₀ ≫ f = uncurry (F ≫ Y.ι) := by
    simp only [f]
    rw [← Category.assoc, e₀, hc₀, hF]
  have hend₁ : W ◁ ι₁ ≫ f = uncurry (F' ≫ Y.ι) := by
    simp only [f]
    rw [← Category.assoc, e₁, hc₁, hF']
  have hfY : Subcomplex.range (curry f) ≤ Y := by
    refine range_curry_le_relativeSections f ?_ ?_ fun t => ?_
    · simp only [f]
      rw [Category.assoc, hcq, ← Category.assoc ι₁, hF, hFq]
      rfl
    · simp only [f]
      rw [associator_inv_naturality_left_assoc, hcA, hF, hFA]
      rfl
    · obtain ⟨y, t⟩ := t
      obtain ⟨ε, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := Fin.exists_fin_two.1 ⟨ε, rfl⟩
      · have e : lift (𝟙 W) (SSet.const ((y, stdSimplex.obj₀Equiv.symm 0) :
            (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) = lift (𝟙 W) (SSet.const y) ≫ W ◁ ι₀ := by
          ext d t <;> rfl
        rw [e, Category.assoc, hend₀, uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
        exact (relativeSections_vertex _).1
      · have e : lift (𝟙 W) (SSet.const ((y, stdSimplex.obj₀Equiv.symm 1) :
            (T ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) = lift (𝟙 W) (SSet.const y) ≫ W ◁ ι₁ := by
          ext d t <;> rfl
        rw [e, Category.assoc, hend₁, uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
        exact (relativeSections_vertex _).1
  refine ⟨Subcomplex.lift (curry f) hfY, ?_, ?_, fun y => ?_⟩
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hend₀]
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hend₁]
  · refine isInvertibleEdge_relativeSections hB _
      (lift (𝟙 W) (SSet.const y) ▷ Δ[1] ≫ c) ?_ fun w => ?_
    · refine (SSet.yonedaEquiv_comp (lift (SSet.const y) (𝟙 _) ≫ Subcomplex.lift (curry f) hfY)
        Y.ι).symm.trans ?_
      rw [Category.assoc, Subcomplex.lift_ι, ← curry_natural_left]
      simp only [f]
      rw [← Category.assoc]
      congr 3
    · obtain ⟨J⟩ := (hcinv ((lift (𝟙 W) (SSet.const y)).app _ w)).nonempty_invStruct
      exact CoreKan.isInvertibleEdge_of_invStruct (J.ofEq (congrArg SSet.yonedaEquiv (by
        rw [lift_whiskerRight_assoc, const_comp])))

/-- **Restriction along `j` is an equivalence** of the sections that are `B` on `A` and send the
components of `H` to coCartesian edges. -/
theorem exists_transport_isEquivalence [Quasicategory S] (hq : IsCoCartesianFibration q) [Mono m]
    {W₁ A₁ : SSet.{u}} {j : W₁ ⟶ W} {σ : W ⟶ W₁} {H : W ⊗ Δ[1] ⟶ W} {jA : A₁ ⟶ A}
    [Mono j] {m₁ : A₁ ⟶ W₁} [Mono m₁] {σA : A ⟶ A₁} {HA : A ⊗ Δ[1] ⟶ A}
    {H₁ : W₁ ⊗ Δ[1] ⟶ W₁} {HA₁ : A₁ ⊗ Δ[1] ⟶ A₁}
    (hσ : ι₀ ≫ H = σ ≫ j) (hH : ι₁ ≫ H = 𝟙 W) (hm : m₁ ≫ j = jA ≫ m)
    (hσA : σA ≫ m₁ = m ≫ σ) (hHA : HA ≫ m = m ▷ Δ[1] ≫ H) (hH₁ : H₁ ≫ j = j ▷ Δ[1] ≫ H)
    (hHA₁' : HA₁ ≫ m₁ = m₁ ▷ Δ[1] ≫ H₁) (hB : B ≫ q = m ≫ v)
    (hBc : ∀ a : A _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ HA ≫ B)))
    (P₁ : (W₁ ⟶ V) → Prop) (hres : ∀ f : W ⟶ V, f ≫ q = v → P f → P₁ (j ≫ f))
    (hPH : ∀ f : W ⟶ V, f ≫ q = v → P f → ∀ w : W _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H ≫ f)))
    (hP₁H : ∀ g : W₁ ⟶ V, g ≫ q = j ≫ v → P₁ g → ∀ w : W₁ _⦋0⦌,
      IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ H₁ ≫ g)))
    (hend : ∀ (g : W₁ ⟶ V) (L : W ⊗ Δ[1] ⟶ V), g ≫ q = j ≫ v → P₁ g → ι₀ ≫ L = σ ≫ g →
      L ≫ q = H ≫ v →
      (∀ w : W _⦋0⦌,
        IsCoCartesianEdge q (yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ L))) →
      P (ι₁ ≫ L)) :
    ∃ i : (relativeSections q v P m B : SSet.{u}) ⟶
        (relativeSections q (j ≫ v) P₁ m₁ (jA ≫ B) : SSet.{u}),
      i ≫ (relativeSections q (j ≫ v) P₁ m₁ (jA ≫ B)).ι =
          (relativeSections q v P m B).ι ≫ (MonoidalClosed.pre j).app V ∧
        IsEquivalence i := by
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hHA₁ : ι₁ ≫ HA = 𝟙 A := by
    rw [← cancel_mono m, Category.assoc, hHA, ι₁_comp_assoc, hH, Category.comp_id,
      Category.id_comp]
  have hHA₀ : σA ≫ jA = ι₀ ≫ HA := by
    rw [← cancel_mono m, Category.assoc, ← hm, ← Category.assoc, hσA, Category.assoc, ← hσ,
      Category.assoc, hHA, ι₀_comp_assoc]
  have := fun T : SSet.{u} => mono_whiskerRight (m := m) T
  let Y := relativeSections q v P m B
  let X := relativeSections q (j ≫ v) P₁ m₁ (jA ≫ B)
  let U : W₁ ⊗ (X : SSet.{u}) ⟶ V := uncurry X.ι
  let U' : W ⊗ (Y : SSet.{u}) ⟶ V := uncurry Y.ι
  -- the push forward
  obtain ⟨L, hLq, hLA, hL₀, hLc⟩ := hq.exists_coCartesian_homotopy_of_mono (m ▷ (X : SSet.{u}))
    (σ ▷ _ ≫ U) (fst W (X : SSet.{u}) ▷ Δ[1] ≫ H ≫ v) (fst A (X : SSet.{u}) ▷ Δ[1] ≫ HA ≫ B)
    (by rw [ι₀_comp_assoc, ← Category.assoc ι₀, hσ, Category.assoc, Category.assoc,
      uncurry_relativeSections_comp, whiskerRight_fst_assoc])
    (by rw [Category.assoc, Category.assoc, hB, ← Category.assoc HA, hHA, Category.assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst])
    (by rw [ι₀_comp_assoc, ← comp_whiskerRight_assoc, ← hσA, comp_whiskerRight_assoc,
      whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc, ← Category.assoc σA, hHA₀,
      Category.assoc])
    (fun k => by
      rw [lift_whiskerRight_assoc, const_comp]
      exact hBc _)
  have hrA : m ▷ _ ≫ ι₁ ≫ L = fst A (X : SSet.{u}) ≫ B := by
    rw [← ι₁_comp_assoc, hLA, ι₁_comp_assoc, ← Category.assoc ι₁, hHA₁, Category.id_comp]
  have hrq : (ι₁ ≫ L) ≫ q = fst W (X : SSet.{u}) ≫ v := by
    rw [Category.assoc, hLq, ι₁_comp_assoc, ← Category.assoc ι₁, hH, Category.id_comp]
  have hrP : ∀ x : (X : SSet.{u}) _⦋0⦌, P (lift (𝟙 W) (SSet.const x) ≫ ι₁ ≫ L) := fun x => by
    rw [← ι₁_comp_assoc]
    refine hend _ _ (relativeSections_vertex x).2 (relativeSections_vertex x).1 ?_ ?_ fun w => ?_
    · rw [ι₀_comp_assoc, hL₀, lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc,
        Category.comp_id, comp_const]
    · rw [Category.assoc, hLq, ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight,
        Category.id_comp]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hLc _
  let r : (X : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry (ι₁ ≫ L)) (range_curry_le_relativeSections _ hrq hrA hrP)
  -- the restriction
  let i : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift (curry (j ▷ _ ≫ U'))
    (range_curry_le_relativeSections _
      (by rw [Category.assoc, uncurry_relativeSections_comp, whiskerRight_fst_assoc])
      (by rw [← comp_whiskerRight_assoc, hm, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc])
      fun y => by
        rw [lift_whiskerRight_assoc, Category.id_comp]
        have e : lift j (SSet.const y) ≫ U' = j ≫ lift (𝟙 W) (SSet.const y) ≫ U' := by
          rw [comp_lift_assoc, Category.comp_id, comp_const]
        rw [e]
        exact hres _ (relativeSections_vertex y).2 (relativeSections_vertex y).1)
  have hiU : W₁ ◁ i ≫ U = j ▷ _ ≫ U' := by
    rw [← uncurry_natural_left, Subcomplex.lift_ι, uncurry_curry]
  have hH₁₁ : ι₁ ≫ H₁ = 𝟙 W₁ := by
    rw [← cancel_mono j, Category.assoc, hH₁, ι₁_comp_assoc, hH, Category.comp_id,
      Category.id_comp]
  have hHA₁₁ : ι₁ ≫ HA₁ = 𝟙 A₁ := by
    rw [← cancel_mono m₁, Category.assoc, hHA₁', ι₁_comp_assoc, hH₁₁, Category.comp_id,
      Category.id_comp]
  have hjA : HA₁ ≫ jA = jA ▷ Δ[1] ≫ HA := by
    rw [← cancel_mono m, Category.assoc, ← hm, ← Category.assoc HA₁, hHA₁', Category.assoc, hH₁,
      Category.assoc, hHA, ← comp_whiskerRight_assoc, hm, comp_whiskerRight_assoc]
  have hjB : (jA ≫ B) ≫ q = m₁ ≫ j ≫ v := by
    rw [Category.assoc, hB, ← Category.assoc jA, ← hm, Category.assoc]
  -- pushed and restricted universal families
  let Φ : (W ⊗ (Y : SSet.{u})) ⊗ Δ[1] ⟶ W ⊗ (Y : SSet.{u}) :=
    lift (fst W (Y : SSet.{u}) ▷ Δ[1] ≫ H) (fst _ Δ[1] ≫ snd W (Y : SSet.{u}))
  let Φ₁ : (W₁ ⊗ (X : SSet.{u})) ⊗ Δ[1] ⟶ W₁ ⊗ (X : SSet.{u}) :=
    lift (fst W₁ (X : SSet.{u}) ▷ Δ[1] ≫ H₁) (fst _ Δ[1] ≫ snd W₁ (X : SSet.{u}))
  have hi : i ≫ X.ι = Y.ι ≫ (MonoidalClosed.pre j).app V := by
    apply uncurry_injective
    rw [Subcomplex.lift_ι, uncurry_curry, SectionKan.uncurry_pre]
  refine ⟨i, hi, quasicategory_relativeSections,
    quasicategory_relativeSections, r, ?_, ?_⟩
  · refine areNaturallyEquivalent_of_ends hq hB (𝟙 _) (i ≫ r) (Φ ≫ U') ((W ◁ i) ▷ Δ[1] ≫ L)
      ?_ ?_ ?_ (fun k => ?_) (fun k => ?_) ?_ ?_
    · simp only [Φ]
      rw [Category.assoc, Category.assoc, uncurry_relativeSections_comp, hLq, lift_fst_assoc,
        Category.assoc, ← comp_whiskerRight_assoc, whiskerLeft_fst]
    · simp only [Φ]
      rw [comp_lift_assoc, ι₀_comp_assoc (h := L), hL₀, ← Category.assoc (W ◁ i),
        whisker_exchange, Category.assoc, hiU, ι₀_comp_assoc, hσ, ι₀_fst_assoc,
        ← comp_whiskerRight_assoc]
      congr 1
    · simp only [Φ]
      rw [← comp_whiskerRight_assoc, ← whisker_exchange, comp_whiskerRight_assoc, hLA,
        ← comp_whiskerRight_assoc, whiskerLeft_fst, comp_lift_assoc, ← comp_whiskerRight_assoc,
        whiskerRight_fst, comp_whiskerRight_assoc, ← hHA, whiskerRight_fst_assoc,
        whiskerRight_snd, ← lift_whiskerRight_assoc, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc, lift_fst_assoc]
    · obtain ⟨w, y⟩ := k
      have e : lift (SSet.const ((w, y) : (W ⊗ (Y : SSet.{u})) _⦋0⦌)) (𝟙 Δ[1]) ≫ Φ =
          (lift (SSet.const w) (𝟙 Δ[1]) ≫ H) ≫ lift (𝟙 W) (SSet.const y) := by
        ext d t <;> rfl
      rw [← Category.assoc, e, Category.assoc, Category.assoc]
      exact hPH _ (relativeSections_vertex y).2 (relativeSections_vertex y).1 w
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hLc _
    · simp only [Φ]
      rw [comp_lift_assoc, ι₁_comp_assoc, hH, Category.comp_id, ι₁_fst_assoc, lift_fst_snd,
        Category.id_comp, Category.id_comp]
    · rw [ι₁_comp_assoc, Category.assoc, Subcomplex.lift_ι, uncurry_natural_left, uncurry_curry]
  · refine areNaturallyEquivalent_of_ends hq hjB (r ≫ i) (𝟙 _) (j ▷ (X : SSet.{u}) ▷ Δ[1] ≫ L)
      (Φ₁ ≫ U) ?_ ?_ ?_ (fun k => ?_) (fun k => ?_) ?_ ?_
    · simp only [Φ₁]
      rw [Category.assoc, Category.assoc, uncurry_relativeSections_comp, hLq, lift_fst_assoc,
        Category.assoc, ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc,
        ← Category.assoc H₁, hH₁, Category.assoc]
    · simp only [Φ₁]
      rw [comp_lift_assoc, ι₀_comp_assoc (h := L), hL₀, ι₀_comp_assoc, ι₀_fst_assoc,
        ← comp_whiskerRight_assoc]
      have e : ι₀ ≫ H₁ = j ≫ σ := by
        rw [← cancel_mono j, Category.assoc, hH₁, ι₀_comp_assoc, hσ, Category.assoc]
      rw [e]
      congr 1
    · simp only [Φ₁]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, hm, comp_whiskerRight,
        comp_whiskerRight_assoc, hLA, ← comp_whiskerRight_assoc, whiskerRight_fst,
        comp_whiskerRight_assoc, ← Category.assoc (jA ▷ Δ[1]), ← hjA, Category.assoc,
        comp_lift_assoc, ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc,
        ← hHA₁', whiskerRight_fst_assoc, whiskerRight_snd,
        ← lift_whiskerRight_assoc, comp_whiskerRight_assoc,
        whiskerRight_uncurry_relativeSections, whiskerRight_fst_assoc, lift_fst_assoc]
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hLc _
    · obtain ⟨w, y⟩ := k
      have e : lift (SSet.const ((w, y) : (W₁ ⊗ (X : SSet.{u})) _⦋0⦌)) (𝟙 Δ[1]) ≫ Φ₁ =
          (lift (SSet.const w) (𝟙 Δ[1]) ≫ H₁) ≫ lift (𝟙 W₁) (SSet.const y) := by
        ext d t <;> rfl
      rw [← Category.assoc, e, Category.assoc, Category.assoc]
      exact hP₁H _ (relativeSections_vertex y).2 (relativeSections_vertex y).1 w
    · rw [ι₁_comp_assoc, Category.assoc, Subcomplex.lift_ι, uncurry_natural_left, uncurry_curry,
        ← Category.assoc (W₁ ◁ r), whisker_exchange, Category.assoc, ← uncurry_natural_left,
        Subcomplex.lift_ι, uncurry_curry]
    · simp only [Φ₁]
      rw [comp_lift_assoc, ι₁_comp_assoc, hH₁₁, Category.comp_id, ι₁_fst_assoc, lift_fst_snd,
        Category.id_comp, Category.id_comp]

end FieldTheoryResults.DefectTriple

end
