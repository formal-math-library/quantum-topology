/-
K-injective resolutions of complexes that towers reach degree by degree.
-/
import Canon.Lemmas.InfinityCat.RightComplete.LiftingEdge
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

/-!
# K-injective resolutions and stabilising towers

Let a complex `K` map to a tower of complexes `T l` so that in each degree the maps are
isomorphisms for `l` large. Then `0 ⟶ K ⟶ ∏ T l ⟶ ∏ T l ⟶ 0` is split exact in every degree.
If exact products of groups of sections detect quasi-isomorphisms and see each `T l` as they see a
K-injective resolution of it, they see `K` as they see its own K-injective resolutions. So the
derived functors of these sections need no bound on their amplitude.

## Main definitions

* `CochainComplex.piComplex`: the product of a sequence of complexes, degree by degree.

## Main results

* `CochainComplex.isKInjective_piComplex`: a product of K-injective complexes is K-injective.
* `CochainComplex.quasiIso_map_piMap`: additive functors to abelian groups that preserve products
  see a product of quasi-isomorphisms as a quasi-isomorphism.
* `CochainComplex.quasiIso_map_of_stabilising`: the criterion.
-/

noncomputable section

open CategoryTheory Limits

universe w v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A map of mapping cones given by quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_mappingCone_map {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    [QuasiIso a] [QuasiIso b] : QuasiIso (mappingCone.map φ₁ φ₂ a b comm) := by
  let := HasDerivedCategory.standard C
  let f := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap φ₁ φ₂ a b comm)
  have : IsIso (DerivedCategory.Q.map (mappingCone.map φ₁ φ₂ a b comm)) :=
    Pretriangulated.isIso₃_of_isIso₁₂ f (DerivedCategory.mappingCone_triangle_distinguished φ₁)
      (DerivedCategory.mappingCone_triangle_distinguished φ₂)
      (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))
      (inferInstanceAs (IsIso (DerivedCategory.Q.map b)))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 this

/-- If a map of mapping cones and its second component are quasi-isomorphisms, so is the first. -/
theorem quasiIso_of_mappingCone_map {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁)
    (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    [QuasiIso b] [QuasiIso (mappingCone.map φ₁ φ₂ a b comm)] : QuasiIso a := by
  let := HasDerivedCategory.standard C
  let f := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap φ₁ φ₂ a b comm)
  have : IsIso (DerivedCategory.Q.map a) :=
    Pretriangulated.isIso₁_of_isIso₂₃ f (DerivedCategory.mappingCone_triangle_distinguished φ₁)
      (DerivedCategory.mappingCone_triangle_distinguished φ₂)
      (inferInstanceAs (IsIso (DerivedCategory.Q.map b)))
      (inferInstanceAs (IsIso (DerivedCategory.Q.map (mappingCone.map φ₁ φ₂ a b comm))))
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 this

variable [HasLimitsOfShape (Discrete ℕ) C]

instance : (lim : (Discrete ℕ ⥤ C) ⥤ C).Additive where
  map_add {X Y f g} := limit.hom_ext fun l ↦ by simp

/-- The diagram of a sequence of complexes. -/
abbrev sequenceDiagram (J : ℕ → CochainComplex C ℤ) : CochainComplex (Discrete ℕ ⥤ C) ℤ where
  X n := Discrete.functor fun l ↦ (J l).X n
  d i j := Discrete.natTrans fun l ↦ (J l.as).d i j
  shape i j h := NatTrans.ext (funext fun l ↦ (J l.as).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun l ↦ (J l.as).d_comp_d i j k)

/-- The product of a sequence of complexes, degree by degree. -/
def piComplex (J : ℕ → CochainComplex C ℤ) : CochainComplex C ℤ :=
  ((lim : (Discrete ℕ ⥤ C) ⥤ C).mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequenceDiagram J)

variable {J J' : ℕ → CochainComplex C ℤ}

/-- The projections from the product. -/
def piProj (J : ℕ → CochainComplex C ℤ) (l : ℕ) : piComplex J ⟶ J l where
  f n := limit.π ((sequenceDiagram J).X n) ⟨l⟩
  comm' i j _ := (limMap_π ((sequenceDiagram J).d i j) ⟨l⟩).symm

@[reassoc]
theorem piComplex_d_piProj (J : ℕ → CochainComplex C ℤ) (l : ℕ) (i j : ℤ) :
    (piComplex J).d i j ≫ (piProj J l).f j = (piProj J l).f i ≫ (J l).d i j :=
  ((piProj J l).comm i j).symm

/-- A map to a term of the product is determined by its components. -/
theorem piComplexX_hom_ext {Z : C} {n : ℤ} {f g : Z ⟶ (piComplex J).X n}
    (h : ∀ l, f ≫ (piProj J l).f n = g ≫ (piProj J l).f n) : f = g :=
  limit.hom_ext fun l ↦ h l.as

/-- Maps to the product are determined by their components. -/
theorem piProj_hom_ext {K : CochainComplex C ℤ} {f g : K ⟶ piComplex J}
    (h : ∀ l, f ≫ piProj J l = g ≫ piProj J l) : f = g :=
  HomologicalComplex.hom_ext _ _ fun n ↦ piComplexX_hom_ext fun l ↦ congr($(h l).f n)

/-- The map to a term of the product with given components. -/
def piLiftX {Z : C} {n : ℤ} (f : ∀ l, Z ⟶ (J l).X n) : Z ⟶ (piComplex J).X n :=
  limit.lift ((sequenceDiagram J).X n) (Fan.mk Z f)

@[reassoc (attr := simp)]
theorem piLiftX_piProj {Z : C} {n : ℤ} (f : ∀ l, Z ⟶ (J l).X n) (l : ℕ) :
    piLiftX f ≫ (piProj J l).f n = f l :=
  limit.lift_π _ _

/-- The map to the product with given components. -/
def piLift {K : CochainComplex C ℤ} (f : ∀ l, K ⟶ J l) : K ⟶ piComplex J where
  f n := piLiftX fun l ↦ (f l).f n
  comm' i j _ := piComplexX_hom_ext fun l ↦ by
    rw [Category.assoc, piComplex_d_piProj, piLiftX_piProj_assoc, Category.assoc, piLiftX_piProj,
      (f l).comm]

@[reassoc (attr := simp)]
theorem piLift_piProj {K : CochainComplex C ℤ} (f : ∀ l, K ⟶ J l) (l : ℕ) :
    piLift f ≫ piProj J l = f l :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ piLiftX_piProj _ _

/-- The map of products. -/
def piMap (q : ∀ l, J l ⟶ J' l) : piComplex J ⟶ piComplex J' :=
  piLift fun l ↦ piProj J l ≫ q l

/-- The identity minus the transition maps. -/
def piDiff (t : ∀ l, J (l + 1) ⟶ J l) : piComplex J ⟶ piComplex J :=
  piLift fun l ↦ piProj J l - piProj J (l + 1) ≫ t l

/-- A product of K-injective complexes is K-injective. -/
theorem isKInjective_piComplex [∀ l, (J l).IsKInjective] : (piComplex J).IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    have h := fun l ↦ IsKInjective.homotopyZero (f ≫ piProj J l) hK
    refine ⟨{
      hom := fun i j ↦ piLiftX fun l ↦ (h l).hom i j
      zero := fun i j hij ↦ piComplexX_hom_ext fun l ↦ by
        rw [piLiftX_piProj, zero_comp]
        exact (h l).zero i j hij
      comm := fun i ↦ piComplexX_hom_ext fun l ↦ ?_ }⟩
    have e := (h l).comm i
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (i - 1) i from Int.sub_add_cancel i 1)] at e ⊢
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f, add_zero] at e ⊢
    rw [e, Preadditive.add_comp, Category.assoc, Category.assoc, piLiftX_piProj,
      piComplex_d_piProj, piLiftX_piProj_assoc]

/-- A map of products is a map of the diagrams. -/
abbrev sequenceMap (q : ∀ l, J l ⟶ J' l) : sequenceDiagram J ⟶ sequenceDiagram J' where
  f n := Discrete.natTrans fun l ↦ (q l.as).f n
  comm' i j _ := NatTrans.ext (funext fun l ↦ (q l.as).comm i j)

theorem map_sequenceMap (q : ∀ l, J l ⟶ J' l) :
    ((lim : (Discrete ℕ ⥤ C) ⥤ C).mapHomologicalComplex (ComplexShape.up ℤ)).map (sequenceMap q) =
      piMap q :=
  HomologicalComplex.hom_ext _ _ fun n ↦ piComplexX_hom_ext fun l ↦
    (limMap_π _ _).trans (congr($(piLift_piProj (fun l ↦ piProj J l ≫ q l) l).f n)).symm

/-- When products are exact, a product of quasi-isomorphisms is a quasi-isomorphism. -/
theorem quasiIso_piMap [HasExactLimitsOfShape (Discrete ℕ) C] (q : ∀ l, J l ⟶ J' l)
    [∀ l, QuasiIso (q l)] : QuasiIso (piMap q) := by
  have : QuasiIso (sequenceMap q) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    rintro ⟨l⟩
    exact inferInstanceAs (QuasiIso (q l))
  rw [← map_sequenceMap]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

variable (F : C ⥤ AddCommGrpCat.{w}) [F.Additive] [PreservesLimitsOfShape (Discrete ℕ) F]

/-- The comparison of the image of a product with the product of the images. -/
def mapPiComparison (J : ℕ → CochainComplex C ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (piComplex J) ⟶
      piComplex fun l ↦ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (J l) :=
  piLift fun l ↦ (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (piProj J l)

instance (J : ℕ → CochainComplex C ℤ) : IsIso (mapPiComparison F J) := by
  have (n : ℤ) : IsIso ((mapPiComparison F J).f n) := by
    let e := HasLimit.isoOfNatIso
      (Discrete.natIso (F := Discrete.functor (fun l ↦ (J l).X n) ⋙ F)
        (G := Discrete.functor fun l ↦ F.obj ((J l).X n)) fun l ↦ Iso.refl _)
    have h : (mapPiComparison F J).f n =
        ((preservesLimitIso F (Discrete.functor fun l ↦ (J l).X n) ≪≫ e).hom :) :=
      piComplexX_hom_ext (J := fun l ↦ (F.mapHomologicalComplex _).obj (J l)) fun l ↦ by
        refine (piLiftX_piProj _ _).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).trans ?_)
        refine (congrArg (_ ≫ ·) (HasLimit.isoOfNatIso_hom_π _ (⟨l⟩ : Discrete ℕ))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans ?_)
        exact (congrArg (· ≫ _) (preservesLimitIso_hom_π F _ (⟨l⟩ : Discrete ℕ))).trans (Category.comp_id _)
    rw [h]
    exact Iso.isIso_hom _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Such a functor sees a product of quasi-isomorphisms as a quasi-isomorphism. -/
theorem quasiIso_map_piMap (q : ∀ l, J l ⟶ J' l)
    (hq : ∀ l, QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (q l))) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (piMap q)) := by
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have : ∀ l, QuasiIso (G.map (q l)) := hq
  have : QuasiIso (piMap fun l ↦ G.map (q l)) := quasiIso_piMap _
  have e : G.map (piMap q) = (mapPiComparison F J ≫ piMap fun l ↦ G.map (q l)) ≫
      inv (mapPiComparison F J') := by
    rw [IsIso.eq_comp_inv]
    refine piProj_hom_ext fun l ↦ ?_
    simp only [Category.assoc, mapPiComparison, piMap, piLift_piProj, piLift_piProj_assoc]
    refine (congrArg (_ ≫ ·) (piLift_piProj _ l)).trans ?_
    refine (G.map_comp _ _).symm.trans ?_
    rw [piLift_piProj]
    exact G.map_comp _ _
  rw [e]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
omit [HasLimitsOfShape (Discrete ℕ) C] [PreservesLimitsOfShape (Discrete ℕ) F] in
/-- The comparison of mapping cones carries the image of the map to the third term of a short
complex to that of the image. -/
theorem map_descShortComplex_eq (S : ShortComplex (CochainComplex C ℤ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (mappingCone.descShortComplex S) =
      (mappingCone.mapHomologicalComplexIso S.f F).hom ≫
        mappingCone.descShortComplex (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))) := by
  refine (Iso.inv_comp_eq _).1 ?_
  refine HomologicalComplex.hom_ext _ _ fun n ↦ mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
  all_goals
    simp [mappingCone.mapHomologicalComplexIso, mappingCone.mapHomologicalComplexXIso_eq S.f F n
      (n + 1) rfl, mappingCone.mapHomologicalComplexXIso', ← F.map_comp]
  · exact (mappingCone.inl_v_descShortComplex_f
      (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))) _ _ (by omega)).symm
  · exact (mappingCone.inr_f_descShortComplex_f
      (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))) n).symm

omit [HasLimitsOfShape (Discrete ℕ) C] [PreservesLimitsOfShape (Discrete ℕ) F] in
/-- An additive functor sees the map from the cone of a short complex as that of its image. -/
theorem quasiIso_map_descShortComplex_iff (S : ShortComplex (CochainComplex C ℤ)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mappingCone.descShortComplex S)) ↔
      QuasiIso (mappingCone.descShortComplex
        (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ)))) := by
  rw [map_descShortComplex_eq]
  exact quasiIso_iff_comp_left (mappingCone.mapHomologicalComplexIso S.f F).hom _

variable {K : CochainComplex C ℤ} {T : ℕ → CochainComplex C ℤ} {π : ∀ l, K ⟶ T l}
  {t : ∀ l, T (l + 1) ⟶ T l}

/-- A sequence completing a given one from a large index on. -/
theorem piLift_comp_piDiff (hπt : ∀ l, π (l + 1) ≫ t l = π l) : piLift π ≫ piDiff t = 0 :=
  piProj_hom_ext fun l ↦ by simp [piDiff, hπt]

/-- A complex reached by a tower degree by degree is, split in each degree, the kernel of the
identity minus the transitions on the product. -/
theorem nonempty_splitting_of_stabilising (hπt : ∀ l, π (l + 1) ≫ t l = π l) (n : ℤ)
    (hstab : ∃ N, ∀ l, N ≤ l → IsIso ((π l).f n)) :
    Nonempty ((ShortComplex.mk _ _ (piLift_comp_piDiff hπt)).map
      (HomologicalComplex.eval C (ComplexShape.up ℤ) n)).Splitting := by
  obtain ⟨N, hN⟩ := hstab
  have := hN N le_rfl
  have hπ (l : ℕ) : (π (l + 1)).f n ≫ (t l).f n = (π l).f n := congr($(hπt l).f n)
  have ht : ∀ l, N ≤ l → IsIso ((t l).f n) := fun l hl ↦ by
    have := hN l hl
    have := hN (l + 1) (hl.trans l.le_succ)
    exact IsIso.of_isIso_fac_left (hπ l)
  let X := (piComplex T).X n
  let pr (l : ℕ) : X ⟶ (T l).X n := (piProj T l).f n
  -- a preimage: zero in degree `N`, forced above it and below it
  let up : ∀ j : ℕ, X ⟶ (T (N + j)).X n := fun j ↦ Nat.rec (motive := fun j ↦ X ⟶ (T (N + j)).X n) 0
    (fun j a ↦ (a - pr (N + j)) ≫ (have := ht (N + j) (Nat.le_add_right N j); inv ((t (N + j)).f n)))
    j
  let down : ∀ j : ℕ, ∀ l, l + j = N → (X ⟶ (T l).X n) := fun j ↦ Nat.rec
    (motive := fun j ↦ ∀ l, l + j = N → (X ⟶ (T l).X n)) (fun _ _ ↦ 0)
    (fun _ a l h ↦ pr l + a (l + 1) (by omega) ≫ (t l).f n) j
  let a : ∀ l, X ⟶ (T l).X n := fun l ↦
    if h : N ≤ l then up (l - N) ≫ eqToHom (by rw [Nat.add_sub_cancel' h])
    else down (N - l) l (by omega)
  have haN : a N = 0 := by
    have : ∀ j, j = 0 → ∀ h, (up j ≫ eqToHom h : X ⟶ (T N).X n) = 0 := by
      rintro j rfl h
      exact zero_comp
    simp only [a, dif_pos le_rfl]
    exact this _ (Nat.sub_self N) _
  have ha : ∀ l, a l - a (l + 1) ≫ (t l).f n = pr l := fun l ↦ by
    by_cases h : N ≤ l
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have e₁ : ∀ i, i = j → ∀ h, (up i ≫ eqToHom h : X ⟶ (T (N + j)).X n) = up j := by
        rintro i rfl h
        simp
      have e₂ : ∀ i, i = j + 1 → ∀ h,
          (up i ≫ eqToHom h : X ⟶ (T (N + j + 1)).X n) = up (j + 1) := by
        rintro i rfl h
        simp
      simp only [a, dif_pos h, dif_pos (h.trans (Nat.le_succ _))]
      rw [e₁ _ (by omega), e₂ _ (by omega)]
      change up j - ((up j - pr (N + j)) ≫ _) ≫ _ = _
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_sub_cancel]
    · have e : ∀ i h', i = N - l - 1 + 1 → down i l h' =
          pr l + down (N - l - 1) (l + 1) (by omega) ≫ (t l).f n := by
        rintro i h' rfl
        rfl
      have e' : a (l + 1) = down (N - l - 1) (l + 1) (by omega) := by
        by_cases h1 : N ≤ l + 1
        · obtain rfl : N = l + 1 := by omega
          rw [haN]
          have : ∀ i h', i = 0 → down i (l + 1) h' = 0 := by rintro i h' rfl; rfl
          rw [this _ _ (by omega)]
        · simp only [a, dif_neg h1]
          have : ∀ i i' (h₁ : l + 1 + i = N) (h₂ : l + 1 + i' = N),
              down i (l + 1) h₁ = down i' (l + 1) h₂ := by
            intro i i' h₁ h₂
            obtain rfl : i = i' := by omega
            rfl
          exact this _ _ _ _
      rw [e']
      simp only [a, dif_neg h]
      rw [e _ _ (by omega), add_sub_cancel_right]
  let sec : X ⟶ X := piLiftX a
  have hsec : ∀ l, sec ≫ pr l = a l := piLiftX_piProj a
  have hd : ∀ l, (piDiff t).f n ≫ pr l = pr l - pr (l + 1) ≫ (t l).f n := fun l ↦
    congr($(piLift_piProj (fun l ↦ piProj T l - piProj T (l + 1) ≫ t l) l).f n)
  have hu : ∀ l, (piLift π).f n ≫ pr l = (π l).f n := fun l ↦
    congr($(piLift_piProj π l).f n)
  let rN : X ⟶ K.X n := pr N ≫ inv ((π N).f n)
  refine ⟨{ r := rN, s := sec, f_r := ?_, s_g := ?_, id := ?_ }⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hu N)).trans (IsIso.hom_inv_id _))
  · refine piComplexX_hom_ext fun l ↦ ?_
    change (sec ≫ (piDiff t).f n) ≫ pr l = 𝟙 _ ≫ pr l
    rw [Category.assoc, hd, Preadditive.comp_sub, reassoc_of% hsec (l + 1), hsec, ha,
      Category.id_comp]
  · refine piComplexX_hom_ext fun l ↦ ?_
    change ((pr N ≫ inv ((π N).f n)) ≫ (piLift π).f n + (piDiff t).f n ≫ sec) ≫ pr l = 𝟙 _ ≫ pr l
    simp only [Preadditive.add_comp, Category.assoc, hu, hsec, Category.id_comp]
    -- both sides agree at `N` and have the same differences
    let ρ (l : ℕ) : X ⟶ (T l).X n :=
      (pr N ≫ inv ((π N).f n)) ≫ (π l).f n + (piDiff t).f n ≫ a l - pr l
    have hρN : ρ N = 0 := by simp [ρ, haN]
    have hρ : ∀ l, ρ (l + 1) ≫ (t l).f n = ρ l := fun l ↦ by
      have h1 := (piDiff t).f n ≫= ha l
      rw [Preadditive.comp_sub, hd] at h1
      simp only [ρ, Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, hπ]
      linear_combination (norm := abel) -h1
    have hρ0 : ρ l = 0 := by
      rcases le_total N l with h | h
      · induction h with
        | refl => exact hρN
        | step hle ih =>
          have := ht _ hle
          exact (cancel_mono ((t _).f n)).1 ((hρ _).trans (ih.trans zero_comp.symm))
      · have below : ∀ j l, l + j = N → ρ l = 0 := fun j ↦ by
          induction j with
          | zero => exact fun l hl ↦ by obtain rfl : l = N := hl; exact hρN
          | succ j ih => exact fun l hl ↦ by rw [← hρ l, ih (l + 1) (by omega), zero_comp]
        exact below (N - l) l (Nat.add_sub_cancel' h)
    simpa [ρ, sub_eq_zero, Category.assoc] using hρ0

variable {ω : Type*} (G : ω → C ⥤ AddCommGrpCat.{w}) [∀ i, (G i).Additive]
  [∀ i, PreservesLimitsOfShape (Discrete ℕ) (G i)]

/-- **Stabilising towers compute sections of K-injective resolutions.** -/
theorem quasiIso_map_of_stabilising
    (hG : ∀ {K L : CochainComplex C ℤ} (φ : K ⟶ L),
      (∀ i, QuasiIso (((G i).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) → QuasiIso φ)
    (hπt : ∀ l, π (l + 1) ≫ t l = π l) (hstab : ∀ n, ∃ N, ∀ l, N ≤ l → IsIso ((π l).f n))
    {I : CochainComplex C ℤ} [I.IsKInjective] (e : K ⟶ I) [QuasiIso e]
    {J : ℕ → CochainComplex C ℤ} [∀ l, (J l).IsKInjective] (p : ∀ l, I ⟶ J l)
    (q : ∀ l, T l ⟶ J l) (s : ∀ l, J (l + 1) ⟶ J l) (hpq : ∀ l, e ≫ p l = π l ≫ q l)
    (hts : ∀ l, t l ≫ q l = q (l + 1) ≫ s l) (hps : ∀ l, p (l + 1) ≫ s l = p l)
    (hq : ∀ i l, QuasiIso (((G i).mapHomologicalComplex (ComplexShape.up ℤ)).map (q l)))
    (i : ω) : QuasiIso (((G i).mapHomologicalComplex (ComplexShape.up ℤ)).map e) := by
  let S := ShortComplex.mk _ _ (piLift_comp_piDiff hπt)
  let SJ := ShortComplex.mk _ _ (piLift_comp_piDiff hps)
  have hQd : piMap q ≫ piDiff s = piDiff t ≫ piMap q := piProj_hom_ext fun l ↦ by
    simp [piMap, piDiff, hts]
  have hu : (piLift π ≫ piMap q) = e ≫ piLift p := piProj_hom_ext fun l ↦ by
    simp [piMap, hpq]
  have hS' : (piLift π ≫ piMap q) ≫ piDiff s = 0 := by
    rw [Category.assoc, hQd, reassoc_of% piLift_comp_piDiff hπt, zero_comp]
  let S' := ShortComplex.mk _ _ hS'
  let α : S ⟶ S' := { τ₁ := 𝟙 K, τ₂ := piMap q, τ₃ := piMap q, comm₁₂ := Category.id_comp _,
                      comm₂₃ := hQd }
  let β : S' ⟶ SJ := { τ₁ := e, τ₂ := 𝟙 _, τ₃ := 𝟙 _,
                       comm₁₂ := hu.symm.trans (Category.comp_id _).symm,
                       comm₂₃ := (Category.id_comp _).trans (Category.comp_id _).symm }
  let m (i : ω) := (G i).mapHomologicalComplex (ComplexShape.up ℤ)
  have hdesc : ∀ i, QuasiIso (mappingCone.descShortComplex (S'.map (m i))) := fun i ↦ by
    have hSi : (S.map (m i)).ShortExact :=
      HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
        ((nonempty_splitting_of_stabilising hπt n (hstab n)).some.map (G i)).shortExact
    have := mappingCone.quasiIso_descShortComplex hSi
    have hQ := quasiIso_map_piMap (G i) q (hq i)
    let f : S.map (m i) ⟶ S'.map (m i) := (m i).mapShortComplex.map α
    have : QuasiIso f.τ₁ := inferInstanceAs (QuasiIso ((m i).map (𝟙 K)))
    have : QuasiIso f.τ₂ := hQ
    have : QuasiIso f.τ₃ := hQ
    have := quasiIso_mappingCone_map _ _ f.τ₁ f.τ₂ f.comm₁₂.symm
    have h := mappingCone.map_descShortComplex _ _ f
    have : QuasiIso (mappingCone.map (S.map (m i)).f (S'.map (m i)).f f.τ₁ f.τ₂ f.comm₁₂.symm ≫
        mappingCone.descShortComplex (S'.map (m i))) := by
      rw [h]
      infer_instance
    exact quasiIso_of_comp_left (mappingCone.map (S.map (m i)).f (S'.map (m i)).f f.τ₁ f.τ₂
      f.comm₁₂.symm) _
  have hJ : QuasiIso (mappingCone.descShortComplex SJ) := by
    have : QuasiIso (mappingCone.descShortComplex S') := hG _ fun i ↦
      (quasiIso_map_descShortComplex_iff (G i) S').2 (hdesc i)
    have : QuasiIso β.τ₁ := inferInstanceAs (QuasiIso e)
    have : QuasiIso β.τ₂ := inferInstanceAs (QuasiIso (𝟙 _))
    have := quasiIso_mappingCone_map _ _ β.τ₁ β.τ₂ β.comm₁₂.symm
    have h := mappingCone.map_descShortComplex _ _ β
    have : QuasiIso (mappingCone.map S'.f SJ.f β.τ₁ β.τ₂ β.comm₁₂.symm ≫
        mappingCone.descShortComplex SJ) := by
      rw [h]
      change QuasiIso (_ ≫ 𝟙 _)
      rw [Category.comp_id]
      infer_instance
    exact quasiIso_of_comp_left (mappingCone.map S'.f SJ.f β.τ₁ β.τ₂ β.comm₁₂.symm) _
  have : (piComplex J).IsKInjective := isKInjective_piComplex
  have : (mappingCone SJ.f).IsKInjective := isKInjective_mappingCone (φ := piLift p)
  obtain ⟨he, hhe⟩ := (IsKInjective.quasiIso_iff (mappingCone.descShortComplex SJ)).1 hJ
  have hJi : QuasiIso (mappingCone.descShortComplex (SJ.map (m i))) := by
    have : QuasiIso ((m i).map (mappingCone.descShortComplex SJ)) := by
      rw [← hhe]
      exact ((G i).mapHomotopyEquiv he).quasiIso_hom
    exact (quasiIso_map_descShortComplex_iff (G i) SJ).1 this
  let f : S'.map (m i) ⟶ SJ.map (m i) := (m i).mapShortComplex.map β
  have := hdesc i
  have h := mappingCone.map_descShortComplex _ _ f
  have : QuasiIso f.τ₂ := inferInstanceAs (QuasiIso ((m i).map (𝟙 _)))
  have : QuasiIso f.τ₃ := inferInstanceAs (QuasiIso ((m i).map (𝟙 _)))
  have : QuasiIso (mappingCone.map (S'.map (m i)).f (SJ.map (m i)).f f.τ₁ f.τ₂ f.comm₁₂.symm ≫
      mappingCone.descShortComplex (SJ.map (m i))) := by
    rw [h]
    infer_instance
  have := quasiIso_of_comp_right (mappingCone.map (S'.map (m i)).f (SJ.map (m i)).f f.τ₁ f.τ₂
    f.comm₁₂.symm) (mappingCone.descShortComplex (SJ.map (m i)))
  exact quasiIso_of_mappingCone_map _ _ f.τ₁ f.τ₂ f.comm₁₂.symm

end CochainComplex
