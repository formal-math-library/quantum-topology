import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Uniqueness of the group of units

A morphism of commutative monoids of spaces is invertible as soon as its value at `⟨1⟩` is an
isomorphism of the homotopy category.  With this, two functors of groups of units of one functor to
commutative monoids are equivalent: both transformations to the monoids together are a functor on
two cylinders with a common end, and the group of units of this functor joins the two.

## Main results

* `ComplementaryLemmas.SpecialFunctor.isInvertibleEdge_of_isIso_valueHom`: invertible morphisms of
  commutative monoids of spaces.
* `ComplementaryLemmas.SpecialFunctor.areNaturallyEquivalent_unitsFunctor`: uniqueness of the group of
  units.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  Limits SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

namespace IsUnits

variable {S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
  {U V : hoFunctor.obj kanComplexNerve.{w}}

/-- Two inclusions of the units have isomorphic sources. -/
theorem isIso {j : U ⟶ S.obj (fin 1)} {j' : V ⟶ S.obj (fin 1)} (hj : IsUnits S j)
    (hj' : IsUnits S j') {k : U ⟶ V} (hk : k ≫ j' = j) : IsIso k := by
  obtain ⟨l, hl⟩ := (hj.2 j').2 ((hj'.2 j').1 ⟨𝟙 _, Category.id_comp _⟩)
  have := hj.1
  have := hj'.1
  refine ⟨l, ?_, ?_⟩
  · rw [← cancel_mono j, Category.assoc, hl, hk, Category.id_comp]
  · rw [← cancel_mono j', Category.assoc, hk, hl, Category.id_comp]

/-- The inclusion of the units of a group is an isomorphism. -/
theorem isIso_of_isInvertible_id {j : U ⟶ S.obj (fin 1)} (hj : IsUnits S j)
    (h : IsInvertible (points S _) (𝟙 (S.obj (fin 1)))) : IsIso j := by
  obtain ⟨l, hl⟩ := (hj.2 _).2 h
  have := hj.1
  refine ⟨l, ?_, hl⟩
  rw [← cancel_mono j, Category.assoc, hl, Category.comp_id, Category.id_comp]

/-- An isomorphism followed by the inclusion of the units is the inclusion of the units. -/
theorem iso_comp {j : V ⟶ S.obj (fin 1)} (hj : IsUnits S j) (k : U ⟶ V) [IsIso k] :
    IsUnits S (k ≫ j) := by
  have := hj.1
  refine ⟨mono_comp _ _, fun f => Iff.trans ?_ (hj.2 f)⟩
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g ≫ k, Category.assoc _ _ _⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g ≫ inv k, by simp⟩

end IsUnits

/-- A map of simplicial sets keeps commutative squares of edges. -/
theorem homMk_map_comp_eq {X C : SSet.{w}} (φ : X ⟶ C) {x y y' z : X _⦋0⦌} {a b b' c : C _⦋0⦌}
    (hx : φ.app _ x = a) (hy : φ.app _ y = b) (hy' : φ.app _ y' = b') (hz : φ.app _ z = c)
    {e : Edge x y} {e' : Edge y z} {d : Edge x y'} {d' : Edge y' z}
    (h : Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk e'.toTruncated =
        Truncated.HomotopyCategory.homMk d.toTruncated ≫
          Truncated.HomotopyCategory.homMk d'.toTruncated) :
    Truncated.HomotopyCategory.homMk ((e.map φ).ofEq hx hy).toTruncated ≫
      Truncated.HomotopyCategory.homMk ((e'.map φ).ofEq hy hz).toTruncated =
        Truncated.HomotopyCategory.homMk ((d.map φ).ofEq hx hy').toTruncated ≫
          Truncated.HomotopyCategory.homMk ((d'.map φ).ofEq hy' hz).toTruncated := by
  subst hx hy hy' hz
  exact ((hoFunctor.map φ).toFunctor.map_comp _ _).symm.trans
    ((congrArg (hoFunctor.map φ).toFunctor.map h).trans ((hoFunctor.map φ).toFunctor.map_comp _ _))

section Value

variable {C : SSet.{w}} {F G H G' : ((ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj C) _⦋0⦌}

/-- Commutative squares of morphisms have commutative squares of values. -/
theorem valueHom_comp_valueHom_eq {e : Edge F G} {e' : Edge G H} {d : Edge F G'} {d' : Edge G' H}
    (h : Truncated.HomotopyCategory.homMk e.toTruncated ≫
      Truncated.HomotopyCategory.homMk e'.toTruncated =
        Truncated.HomotopyCategory.homMk d.toTruncated ≫
          Truncated.HomotopyCategory.homMk d'.toTruncated) (n : FinBasedSet.Skel) :
    valueHom e n ≫ valueHom e' n = valueHom d n ≫ valueHom d' n :=
  homMk_map_comp_eq _ _ _ _ _ h

/-- The beginning of the homotopy of an edge of functors. -/
theorem ι₀_comp_uncurry (e : Edge F G) :
    ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = homOfVertex F := by
  refine (homOfVertex_app _ _).symm.trans (congrArg homOfVertex ?_)
  rw [← stdSimplex_δ_one_id, δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply, e.src_eq]

/-- The end of the homotopy of an edge of functors. -/
theorem ι₁_comp_uncurry (e : Edge F G) :
    ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e.edge) = homOfVertex G := by
  refine (homOfVertex_app _ _).symm.trans (congrArg homOfVertex ?_)
  rw [← stdSimplex_δ_zero_id, δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
    Equiv.apply_symm_apply, e.tgt_eq]

/-- The values of an edge of functors are the components of its homotopy. -/
theorem valueEdge_eq (e : Edge F G) (n : FinBasedSet.Skel) :
    valueEdge e n = MapEdge.component _ (ι₀_comp_uncurry e) (ι₁_comp_uncurry e) _ := by
  refine Edge.ext ?_
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (comp_evalAt (SSet.yonedaEquiv.symm e.edge) _))
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- The values of a morphism are natural. -/
theorem valueHom_naturality [Quasicategory C] (e : Edge F G) {m n : FinBasedSet.Skel} (f : m ⟶ n) :
    valueHom e m ≫ (segalDiagram (homOfVertex G)).map f =
      (segalDiagram (homOfVertex F)).map f ≫ valueHom e n := by
  unfold valueHom
  rw [valueEdge_eq, valueEdge_eq]
  exact homMk_component_square _ _ _ (nerve.edgeMk (AsSmall.up.map f))

end Value

section Spaces

variable {F G : ((ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}) _⦋0⦌}
  (hF : IsSegalCommMonoid (homOfVertex F)) (hG : IsSegalCommMonoid (homOfVertex G)) (e : Edge F G)

include hF hG

/-- A morphism of commutative monoids of spaces is an isomorphism as soon as its first value is. -/
theorem isIso_valueHom [he : IsIso (valueHom e (fin 1))] (n : ℕ) : IsIso (valueHom e (fin n)) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun T => ?_
  have h₁ := (isSegalCommMonoid_iff _).1 hF T n
  have h₂ := (isSegalCommMonoid_iff _).1 hG T n
  refine (h₂.of_comp_iff' _).1 ?_
  have h₃ : Function.Bijective fun (a : Fin n → (T ⟶ (segalDiagram (homOfVertex F)).obj (fin 1)))
      i => a i ≫ valueHom e (fin 1) :=
    Function.Bijective.piMap fun _ => (isIso_iff_yoneda_map_bijective _).1 he T
  refine (congrArg Function.Bijective (funext fun x => funext fun i => ?_)).mp (h₃.comp h₁)
  exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (valueHom_naturality e _).symm).trans
    (Category.assoc _ _ _).symm)

/-- **A morphism of commutative monoids of spaces is invertible as soon as its first value is.** -/
theorem isInvertibleEdge_of_isIso_valueHom (he : IsIso (valueHom e (fin 1))) :
    IsInvertibleEdge e := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have : Quasicategory ((ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj
    kanComplexNerve.{w}) := inferInstance
  refine (isInvertibleEdge_iff_edge e).2 (isInvertibleEdge_of_components e fun k => ?_)
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective k
  exact (SSet.isInvertibleEdge_iff_isIso_homMk (valueEdge e n)).2 (isIso_valueHom hF hG e n)

end Spaces

/-- Being the inclusion of the units depends on the underlying simplex of an edge only. -/
theorem isUnits_of_edge_eq {F G F' G' :
      ((ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}) _⦋0⦌}
    {e : Edge F G} {e' : Edge F' G'} (h : e.edge = e'.edge)
    (he : IsUnits (segalDiagram (homOfVertex G)) (valueHom e (fin 1))) :
    IsUnits (segalDiagram (homOfVertex G')) (valueHom e' (fin 1)) := by
  obtain rfl : F = F' := by rw [← e.src_eq, h, e'.src_eq]
  obtain rfl : G = G' := by rw [← e.tgt_eq, h, e'.tgt_eq]
  obtain rfl : e = e' := Edge.ext h
  exact he

section Unique

variable {T P : SSet.{w + 1}}
  {A B : P ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
  {U M : T ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
  {k : P ⊗ Δ[1] ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
  (k₀ : ι₀ ≫ k = A) (k₁ : ι₁ ≫ k = B) (hA : ∀ t, IsSegalCommGroup (homOfVertex (A.app _ t)))
  (hB : ∀ t, IsSegalCommMonoid (homOfVertex (B.app _ t)))
  (hk : ∀ t : P _⦋0⦌, IsUnits (segalDiagram (homOfVertex (B.app _ t)))
    (valueHom (MapEdge.component k k₀ k₁ t) (fin 1)))

include hA hB hk

/-- A transformation from groups that consists of inclusions of units is invertible where its target
is a group. -/
theorem isIso_and_isInvertibleEdge_component {t : P _⦋0⦌}
    (ht : IsSegalCommGroup (homOfVertex (B.app _ t))) :
    IsIso (valueHom (MapEdge.component k k₀ k₁ t) (fin 1)) ∧
      IsInvertibleEdge (MapEdge.component k k₀ k₁ t) := by
  have h' := isInvertible_of_isSegalCommGroup ht (𝟙 _)
  have h := (hk t).isIso_of_isInvertible_id h'
  exact ⟨h, isInvertibleEdge_of_isIso_valueHom (hA t).1 (hB t) _ h⟩

variable (f : T ⊗ Δ[1] ⟶ P) (h₀ : ι₀ ≫ f ≫ B = U) (h₁ : ι₁ ≫ f ≫ B = M)
  (hU : ∀ t, IsSegalCommGroup (homOfVertex (U.app _ t)))
  (hf : ∀ t : T _⦋0⦌, IsUnits (segalDiagram (homOfVertex (M.app _ t)))
    (valueHom (MapEdge.component (f ≫ B) h₀ h₁ t) (fin 1)))

include hU hf

/-- For a cylinder in the base whose image under the monoids is the inclusion of the units `U`, the
groups of units over its end are equivalent to `U`. -/
theorem areNaturallyEquivalent_units_end : AreNaturallyEquivalent (ι₁ ≫ f ≫ A) U := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have hb (t : T _⦋0⦌) : IsSegalCommGroup (homOfVertex (B.app _ ((ι₀ ≫ f).app _ t))) := by
    have h : B.app _ ((ι₀ ≫ f).app _ t) = U.app _ t := congrArg (fun g : T ⟶ _ => g.app _ t) h₀
    exact h ▸ hU t
  have a : AreNaturallyEquivalent (ι₀ ≫ f ≫ A) U := by
    refine ⟨(ι₀ ≫ f) ▷ Δ[1] ≫ k, ?_, ?_, fun t => ?_⟩
    · rw [ι₀_comp_assoc, k₀, Category.assoc]
    · rw [ι₁_comp_assoc, k₁, Category.assoc, h₀]
    · refine isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv ?_)
        (isIso_and_isInvertibleEdge_component k₀ k₁ hA hB hk (hb t)).2
      rw [lift_whiskerRight_assoc, SSet.const_comp]
  have b : AreNaturallyEquivalent (ι₀ ≫ f ≫ A) (ι₁ ≫ f ≫ A) := by
    refine ⟨f ≫ A, rfl, rfl, fun t => ?_⟩
    let ε := MapEdge.component f rfl rfl t
    have sq := valueHom_comp_valueHom_eq (homMk_component_square k k₀ k₁ ε) (fin 1)
    have := (isIso_and_isInvertibleEdge_component k₀ k₁ hA hB hk (hb t)).1
    have hε := isUnits_of_edge_eq (e := MapEdge.component (f ≫ B) h₀ h₁ t) (e' := ε.map B) rfl
      (hf t)
    have := (hε.iso_comp (valueHom (MapEdge.component k k₀ k₁ _) (fin 1))).isIso (hk _) sq.symm
    exact isInvertibleEdge_of_edge_eq (f := ε.map A) rfl
      (isInvertibleEdge_of_isIso_valueHom (hA _).1 (hA _).1 _ this)
  exact b.symm.trans a

end Unique

/-- A transformation between functors to commutative monoids is a family of commutative monoids. -/
theorem range_le_commMonoidObjects {T C : SSet.{w}}
    {j : T ⊗ Δ[1] ⟶ (ihom (nerve (AsSmall.{w} FinBasedSet.Skel))).obj C}
    (h₀ : ∀ t, IsSegalCommMonoid (homOfVertex ((ι₀ ≫ j).app _ t)))
    (h₁ : ∀ t, IsSegalCommMonoid (homOfVertex ((ι₁ ≫ j).app _ t))) :
    Subcomplex.range j ≤ commMonoidObjects C := by
  refine range_le_fullSubcomplex (P := {F | IsSegalCommMonoid (homOfVertex F)}) j fun ⟨t, s⟩ => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  exacts [h₀ t, h₁ t]

/-- **The functor of groups of units is unique up to equivalence.** -/
theorem areNaturallyEquivalent_unitsFunctor {T : SSet.{w + 1}}
    {M : T ⟶ (commMonoidObjects kanComplexNerve.{w} : SSet.{w + 1})}
    {U U' : T ⟶ (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1})}
    {j j' : T ⊗ Δ[1] ⟶ (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w}}
    (h₀ : ι₀ ≫ j = U ≫ (commGroupObjects _).ι) (h₁ : ι₁ ≫ j = M ≫ (commMonoidObjects _).ι)
    (hj : ∀ t : T _⦋0⦌, IsUnits (segalDiagram (homOfVertex (M.app _ t).1))
      (valueHom (MapEdge.component j h₀ h₁ t) (fin 1)))
    (h₀' : ι₀ ≫ j' = U' ≫ (commGroupObjects _).ι) (h₁' : ι₁ ≫ j' = M ≫ (commMonoidObjects _).ι)
    (hj' : ∀ t : T _⦋0⦌, IsUnits (segalDiagram (homOfVertex (M.app _ t).1))
      (valueHom (MapEdge.component j' h₀' h₁' t) (fin 1))) : AreNaturallyEquivalent U U' := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  have hG {K : SSet.{w + 1}} (V : K ⟶ (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1}))
      (t : K _⦋0⦌) : IsSegalCommGroup (homOfVertex (V.app _ t).1) :=
    (vertex_mem_fullSubcomplex_iff_pred _ _).1 (V.app _ t).2
  have hM {K : SSet.{w + 1}} (V : K ⟶ (commMonoidObjects kanComplexNerve.{w} : SSet.{w + 1}))
      (t : K _⦋0⦌) : IsSegalCommMonoid (homOfVertex (V.app _ t).1) :=
    (vertex_mem_fullSubcomplex_iff_pred _ _).1 (V.app _ t).2
  let J := Subcomplex.lift j (range_le_commMonoidObjects (h₀ ▸ fun t => (hG U t).1) (h₁ ▸ hM M))
  let J' := Subcomplex.lift j' (range_le_commMonoidObjects (h₀' ▸ fun t => (hG U' t).1)
    (h₁' ▸ hM M))
  have hJ : ι₁ ≫ J = ι₁ ≫ J' := (cancel_mono (commMonoidObjects _).ι).1 (h₁.trans h₁'.symm)
  obtain ⟨A, k, k₀, k₁, hk⟩ := exists_unitsFunctor (pushout.desc J J' hJ)
  refine areNaturallyEquivalent_of_comp_ι (P := {F | IsSegalCommGroup (homOfVertex F)}) ?_
  have e : pushout.inl _ _ ≫ pushout.desc J J' hJ ≫ (commMonoidObjects _).ι = j :=
    (pushout.inl_desc_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)
  have e' : pushout.inr _ _ ≫ pushout.desc J J' hJ ≫ (commMonoidObjects _).ι = j' :=
    (pushout.inr_desc_assoc _ _ _ _).trans (Subcomplex.lift_ι _ _)
  have a := areNaturallyEquivalent_units_end k₀ k₁ (hG A) (hM _) hk (pushout.inl _ _)
    ((congrArg (ι₀ ≫ ·) e).trans h₀) ((congrArg (ι₁ ≫ ·) e).trans h₁) (hG U)
    fun t => isUnits_of_edge_eq (e := MapEdge.component j h₀ h₁ t)
      (congrArg (fun g => SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ g)) e.symm) (hj t)
  have a' := areNaturallyEquivalent_units_end k₀ k₁ (hG A) (hM _) hk (pushout.inr _ _)
    ((congrArg (ι₀ ≫ ·) e').trans h₀') ((congrArg (ι₁ ≫ ·) e').trans h₁') (hG U')
    fun t => isUnits_of_edge_eq (e := MapEdge.component j' h₀' h₁' t)
      (congrArg (fun g => SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ g)) e'.symm) (hj' t)
  rw [← Category.assoc, pushout.condition, Category.assoc] at a
  exact a.symm.trans a'

end ComplementaryLemmas.SpecialFunctor
