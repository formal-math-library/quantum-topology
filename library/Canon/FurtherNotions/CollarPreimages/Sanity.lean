import Canon.FactorizationHomology.Excision.Sanity
import Canon.FactorizationHomology.GluedHomology.Sanity
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.Lemmas.FactorizationHomology.IntervalTruth
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.FurtherNotions.CollarBundles
import Canon.FurtherNotions.CollarPreimages

/-!
# Tests for the manifolds over the disks in an interval

* The preimage functor of `f` is unique.  It sends a disk `U` to `f ⁻¹' U`, a family of disks to the
  family of their preimages, an inclusion to the inclusion of preimages, and disjoint unions to
  disjoint unions.  Its cocone ends at `W`, and consists of the inclusions of the `f ⁻¹' U` in `W`.
* The level sets of `f` over the interior of the interval are manifolds.
* A bundle over the interior of the interval, with finitary preimages of disks, has a preimage
  functor.  It sends isotopy equivalences to equivalences.
* A function has a preimage functor for the interval `[-1, 1]` exactly when it is a collar-gluing
  with finitary pieces and collar.  The cocone is then that of ⊗-excision.
* The projection of the collar of a collar-gluing to the line has a preimage functor, an
  `E₁`-algebra, and the preimage functor of the collar-gluing is a pair of modules over it.
* Example: for the circle cut into two arcs the half-open intervals go to the circle without its
  highest and without its lowest point.
* Non-examples: the constant functions `-1` and `1` have different preimage functors.  There is none
  for a function on an infinite discrete space, for the function that collapses an interval of the
  line, and for an interval that is a point.
-/

namespace ComparisonTheorems.IntervalModules

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
  InfinityCat FactorizationHomology FurtherTheory FurtherNotions

section Preimages

variable {n : ℕ} {J : Set ℝ} {W : Type u} [TopologicalSpace W] {f : C(W, ℝ)}
  {P P' : (IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1}
  {c c' : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1}

/-- A function has at most one preimage functor. -/
theorem IsPreimageFunctor.eq (h : IsPreimageFunctor n J f P c)
    (h' : IsPreimageFunctor n J f P' c') : P = P' ∧ c = c' := by
  obtain ⟨-, -, -, -, hW, hf, rfl, rfl⟩ := h
  obtain ⟨-, -, -, -, hW', hf', rfl, rfl⟩ := h'
  exact ⟨rfl, rfl⟩

/-- The preimage functor sends a disk `U` to the manifold `f ⁻¹' U`. -/
theorem IsPreimageFunctor.app_pt (h : IsPreimageFunctor n J f P c) {U : Set ℝ}
    (hU : IntervalOp.IsDiscLike J U) : ∃ M : GluedMfld.{u} n, M.1 = TopCat.of (f ⁻¹' U) ∧
      P.app _ (IntervalOp.pt hU) = (GluedMfldOp.pt M).1 := by
  obtain ⟨-, -, -, -, hW, hf, rfl, -⟩ := h
  exact ⟨⟨_, hf U hU⟩, rfl, rfl⟩

/-- The preimage functor sends a finite family of disks to the family of their preimages. -/
theorem IsPreimageFunctor.family_app (h : IsPreimageFunctor n J f P c)
    (X : IntervalOp.Fam.{u} J) :
    ∃ M : Fin X.card → GluedMfld.{u} n, (∀ i, (M i).1 = TopCat.of (f ⁻¹' X.mem i)) ∧
      OperadicNerve.family (P.app _ (nerveEquiv.symm X)) = ⟨X.card, M⟩ := by
  obtain ⟨-, -, -, -, hW, hf, rfl, -⟩ := h
  exact ⟨_, fun i => rfl, rfl⟩

/-- The preimage functor sends an inclusion `U ⊆ V` to the inclusion of `f ⁻¹' U` in `f ⁻¹' V`. -/
theorem IsPreimageFunctor.app_inclEdge (h : IsPreimageFunctor n J f P c) {U V : Set ℝ}
    (hU : IntervalOp.IsDiscLike J U) (hV : IntervalOp.IsDiscLike J V) (hUV : U ⊆ V) :
    ∃ (M N : GluedMfld.{u} n) (hM : M.1 = TopCat.of (f ⁻¹' U)) (hN : N.1 = TopCat.of (f ⁻¹' V))
      (g : M ⟶ N), P.app _ (IntervalOp.inclEdge hU hV hUV).edge =
          ((GluedMfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 ∧
        ∀ x : M, (cast (congrArg (fun X : TopCat.{u} => (X : Type u)) hN) (g.1 x) : f ⁻¹' V).1 =
          (cast (congrArg (fun X : TopCat.{u} => (X : Type u)) hM) x : f ⁻¹' U).1 := by
  obtain ⟨-, -, -, -, hW, hf, rfl, -⟩ := h
  let A : IntervalOp.Disc.{u} J := ⟨⟨U, hU⟩⟩
  let B : IntervalOp.Disc.{u} J := ⟨⟨V, hV⟩⟩
  let a : A ⟶ B := ⟨⟨hUV⟩⟩
  refine ⟨(preimages f hf).obj A, (preimages f hf).obj B, rfl, rfl, (preimages f hf).map a, ?_,
    fun x => rfl⟩
  refine Eq.trans ?_ (OperadicNerve.ofNerveUnderlying_app_mk₁ _ _).symm
  exact congrArg ((CoherentNerve.ofNerve _).app _) (nerveMap_app_mk₁ (preimageFamilies f hf)
    ((IntervalOp.Disc.single.{u} J).map a))

/-- **The preimage functor is symmetric monoidal**: it sends disjoint unions to disjoint unions. -/
theorem IsPreimageFunctor.isSymMonFunctor (h : IsPreimageFunctor n J f P c) :
    IsSymMonFunctor (IntervalOp J).2 (GluedMfldOp n).2 P := by
  obtain ⟨-, -, -, -, hW, hf, rfl, -⟩ := h
  exact GluedExcision.isSymMonFunctor_preimageMap (P := finitaryClass n)
    (M := ⟨TopCat.of W, hW⟩) f hf

/-- The cocone of families is that of the inclusions in the ordinary category of manifolds. -/
theorem preimageCocone_eq (hW : IsGluedManifold n W)
    (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U)) :
    preimageCocone f hf hW = GluedExcision.preimageCone (P := finitaryClass n)
      (M := ⟨TopCat.of W, hW⟩) f hf := by
  refine Eq.trans (congrArg (· ≫ CoherentNerve.ofNerve (OperadicNerve.Fam (GluedMfld.forget n)
    GluedMfld.continuous_comp)) (Eq.trans ?_ (nerveHomotopy_whiskerRight _ _).symm))
      (Category.assoc _ _ _)
  exact nerveHomotopy_congr rfl rfl fun _ => heq_of_eq (Subtype.ext (funext fun i => by
    obtain rfl := Subsingleton.elim (0 : Fin 1) i
    rfl))

/-- The cocone starts at the restriction of the preimage functor to single disks. -/
theorem IsPreimageFunctor.ι₀_comp (h : IsPreimageFunctor n J f P c) :
    ι₀ ≫ c = nerveMap (IntervalOp.Disc.single J) ≫ P := by
  obtain ⟨-, -, -, -, hW, hf, rfl, rfl⟩ := h
  exact ι₀_nerveCocone_assoc (preimageInclusions f hf hW) _

/-- The cocone ends constantly at the manifold `W`. -/
theorem IsPreimageFunctor.ι₁_comp (h : IsPreimageFunctor n J f P c) :
    ∃ M : GluedMfld.{u} n, M.1 = TopCat.of W ∧ ι₁ ≫ c = SSet.const (GluedMfldOp.pt M).1 := by
  obtain ⟨-, -, -, -, hW, hf, rfl, rfl⟩ := h
  exact ⟨⟨_, hW⟩, rfl, ι₁_nerveCocone_assoc (preimageInclusions f hf hW) _⟩

/-- The component of the cocone at a disk `U` is the inclusion of `f ⁻¹' U` in `W`. -/
theorem IsPreimageFunctor.component (h : IsPreimageFunctor n J f P c) (U : IntervalOp.Disc.{u} J) :
    ∃ (M N : GluedMfld.{u} n) (hM : M.1 = TopCat.of (f ⁻¹' U.down.1)) (hN : N.1 = TopCat.of W)
      (g : M ⟶ N), SSet.yonedaEquiv (lift (SSet.const (nerveEquiv.symm U)) (𝟙 Δ[1]) ≫ c) =
          ((GluedMfldOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 ∧
        ∀ x : M, (cast (congrArg (fun X : TopCat.{u} => (X : Type u)) hN) (g.1 x) : W) =
          (cast (congrArg (fun X : TopCat.{u} => (X : Type u)) hM) x : f ⁻¹' U.down.1).1 := by
  obtain ⟨-, -, -, -, hW, hf, rfl, rfl⟩ := h
  refine ⟨(preimages f hf).obj U, ⟨_, hW⟩, rfl, rfl, ⟨⟨Subtype.val, continuous_subtype_val⟩,
    .subtypeVal⟩, ?_, fun x => rfl⟩
  rw [preimageCocone_eq]
  refine (component_comp (nerveCocone (GluedExcision.preimagesCocone (P := finitaryClass n)
    (M := ⟨TopCat.of W, hW⟩) f hf)) _ _).trans ?_
  exact congrArg ((GluedMfldOp.ofNerve n ≫ (underlying (GluedMfldOp n).2).ι).app _)
    (component_nerveHomotopy _ _)

/-- A level set of the restriction of `f` over a set `s` is a level set of `f`. -/
def levelHomeomorph (f : C(W, ℝ)) {s : Set ℝ} (t : s) :
    (s.restrictPreimage f ⁻¹' {t}) ≃ₜ (f ⁻¹' {(t : ℝ)}) where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
  invFun x := ⟨⟨x.1, by rw [mem_preimage, x.2]; exact t.2⟩, Subtype.ext x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The level sets over the interior of `J` are manifolds of dimension `n - 1`. -/
theorem IsPreimageFunctor.isManifold_level (h : IsPreimageFunctor n J f P c) {t : ℝ}
    (ht : t ∈ interior J) : IsCollarGluing.IsManifold (n - 1) (f ⁻¹' {t}) := by
  obtain ⟨Y, _, e, hY, he⟩ := h.2.2.2.1 ⟨t, ht⟩
  exact hY.of_homeomorph ((e.preimageSingletonHomeomorph he).symm.trans (levelHomeomorph f ⟨t, ht⟩))

/-- **Isotopy equivalences go to equivalences** if `f` is a bundle over the interior of `J`. -/
theorem isLocallyConstant_preimageMap (hJ : J.OrdConnected) (hfJ : ∀ x, f x ∈ J)
    (hb : ∀ t, ∃ (Y : Type u) (_ : TopologicalSpace Y)
      (e : Bundle.Trivialization Y ((interior J).restrictPreimage f)), t ∈ e.baseSet)
    (hW : IsGluedManifold n W)
    (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U)) :
    IntervalOp.IsLocallyConstant J (preimageMap f hf) := by
  obtain ⟨Y, _, e, he⟩ := exists_homeomorph_prod isOpen_interior hJ.interior hb
  exact fun U V h => GluedExcision.isInvertibleEdge_map_preimageMap (P := finitaryClass n)
    (M := ⟨TopCat.of W, hW⟩) hf hJ (fun x => congrArg Subtype.val (he x)) hfJ h

/-- **Existence.**  Let `f` be a function on a finitary manifold with values in the interval `J`,
not a point, that is the projection of a product `Y × interior J` over the interior of `J`.  If the
preimages of the disks in `J` are finitary, then `f` has a preimage functor. -/
theorem exists_isPreimageFunctor (hJ : J.OrdConnected) (hJ' : J.Nontrivial) (hfJ : ∀ x, f x ∈ J)
    {Y : Type u}
    [TopologicalSpace Y] (hY : IsCollarGluing.IsManifold (n - 1) Y)
    (e : (f ⁻¹' interior J) ≃ₜ Y × interior J) (he : ∀ x, ((e x).2 : ℝ) = f x)
    (hW : IsGluedManifold n W)
    (hf : ∀ U, IntervalOp.IsDiscLike J U → IsGluedManifold n (f ⁻¹' U)) :
    ∃ P c, IsPreimageFunctor n J f P c := by
  have h := exists_trivialization (p := (interior J).restrictPreimage f) e fun x =>
    Subtype.ext (he x)
  exact ⟨_, _, hJ, hJ', hfJ, fun t => let ⟨e, ht⟩ := h t; ⟨Y, inferInstance, e, hY, ht⟩,
    hW, hf, rfl, rfl⟩

end Preimages

section CollarGluing

variable {n : ℕ} {W : Type u} [TopologicalSpace W] {f : C(W, ℝ)}
  {P : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ (GluedMfldOp.{u} n).1}
  {c : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1}

/-- A function with a preimage functor for the interval `[-1, 1]` is a collar-gluing. -/
theorem IsPreimageFunctor.isCollarGluing (h : IsPreimageFunctor n (Icc (-1 : ℝ) 1) f P c) :
    IsCollarGluing n f := by
  obtain ⟨-, -, hf, hb, hW, -⟩ := id h
  have h₀ : (0 : ℝ) ∈ interior (Icc (-1 : ℝ) 1) := by rw [interior_Icc]; constructor <;> norm_num
  refine ⟨hW.isManifold, hf, h.isManifold_level h₀, ?_⟩
  rw [interior_Icc] at hb h₀
  have : PreconnectedSpace (Ioo (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  intro t
  obtain ⟨e, ht⟩ := exists_trivialization_fibre
    (fun t => let ⟨Y, _, e, _, ht⟩ := hb t; ⟨Y, _, e, ht⟩) ⟨0, h₀⟩ t
  exact ⟨e.transFiberHomeomorph (levelHomeomorph f ⟨0, h₀⟩), ht⟩

/-- The interval `[-1, 1]` has more than one point. -/
theorem nontrivial_Icc : (Icc (-1 : ℝ) 1).Nontrivial :=
  ⟨-1, left_mem_Icc.2 (by norm_num), 1, right_mem_Icc.2 (by norm_num), by norm_num⟩

/-- The half-open interval `[-1, 1)` is a disk in `[-1, 1]`. -/
theorem isDiscLike_Ico : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ico (-1 : ℝ) 1) :=
  (IntervalOp.isBasic_Icc_iff.2 (.inl ⟨1, by norm_num, le_rfl, rfl⟩)).isDiscLike

/-- The half-open interval `(-1, 1]` is a disk in `[-1, 1]`. -/
theorem isDiscLike_Ioc : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ioc (-1 : ℝ) 1) :=
  (IntervalOp.isBasic_Icc_iff.2 (.inr (.inr ⟨-1, le_rfl, by norm_num, rfl⟩))).isDiscLike

/-- The open interval `(-1, 1)` is a disk in `[-1, 1]`. -/
theorem isDiscLike_Ioo : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1) :=
  (IntervalOp.isBasic_Icc_iff.2 (.inr (.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩))).isDiscLike

/-- **Collar-gluings.**  A function has a preimage functor for the interval `[-1, 1]` exactly when
it is a collar-gluing with finitary pieces and collar. -/
theorem exists_isPreimageFunctor_iff :
    (∃ P c, IsPreimageFunctor n (Icc (-1 : ℝ) 1) f P c) ↔ IsCollarGluing n f ∧
      IsGluedManifold n (f ⁻¹' Ico (-1 : ℝ) 1) ∧ IsGluedManifold n (f ⁻¹' Ioc (-1 : ℝ) 1) ∧
        IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) := by
  constructor
  · rintro ⟨P, c, h⟩
    obtain ⟨-, -, -, -, -, hf, -⟩ := id h
    exact ⟨h.isCollarGluing, hf _ isDiscLike_Ico, hf _ isDiscLike_Ioc,
      (hf _ isDiscLike_Ioo).of_homeomorph h.isCollarGluing.nonempty_homeomorph_prod_real.some⟩
  · rintro ⟨hf, left, right, collar⟩
    have hW : IsGluedManifold n W := .glue f hf left right collar
    have h : GluedExcision.IsMemberGluing (P := finitaryClass n)
        (M := ⟨TopCat.of W, hW⟩) f := ⟨hf, left, right, collar⟩
    obtain ⟨e, he⟩ : ∃ e : (f ⁻¹' interior (Icc (-1 : ℝ) 1)) ≃ₜ
        (f ⁻¹' {(0 : ℝ)}) × interior (Icc (-1 : ℝ) 1), ∀ x, ((e x).2 : ℝ) = f x := by
      rw [interior_Icc]
      exact hf.exists_homeomorph_prod_Ioo
    exact exists_isPreimageFunctor ordConnected_Icc nontrivial_Icc hf.2.1 hf.2.2.1 e he hW fun _ =>
      h.mem_preimage

/-- The cocone is that of ⊗-excision, which has the subsets of `[-1, 1]` with finitary preimage as
its index category. -/
theorem IsPreimageFunctor.excisionCocone {M : GluedMfld.{u} n} {f : C(M, ℝ)}
    (h : IsPreimageFunctor n (Icc (-1 : ℝ) 1) f P c)
    (hf : GluedExcision.IsMemberGluing (P := finitaryClass n) (M := M) f) :
    hf.indexChains.hom ▷ Δ[1] ≫ c = nerveCocone (IsGluedExcisive.preimageCocone n f) ≫
      GluedMfldOp.ofNerve n ≫ (underlying (GluedMfldOp.{u} n).2).ι := by
  obtain ⟨-, -, -, -, hW, hU, rfl, rfl⟩ := h
  exact (congrArg (hf.indexChains.hom ▷ Δ[1] ≫ ·) ((preimageCocone_eq hW hU).trans
    (Category.comp_id _).symm)).trans ((hf.indexChains_comp_cocone (𝟙 (GluedMfldOp.{u} n).1)).trans
      (congrArg (nerveCocone (IsGluedExcisive.preimageCocone n f) ≫ ·) (Category.comp_id _)))

/-- **The collar of a collar-gluing.**  The projection `f ⁻¹' {0} × ℝ → ℝ` of the collar has a
preimage functor.  It is an `E₁`-algebra, with value `f ⁻¹' {0} × U` at a disk `U`, and the preimage
functor of the collar-gluing is a pair of modules over it. -/
theorem IsPreimageFunctor.exists_isModulePair (h : IsPreimageFunctor n (Icc (-1 : ℝ) 1) f P c) :
    ∃ P₀ c₀, IsPreimageFunctor n univ (ContinuousMap.snd : C((f ⁻¹' {(0 : ℝ)}) × ℝ, ℝ)) P₀ c₀ ∧
      IsModulePair (GluedMfldOp n).2 P₀ P := by
  obtain ⟨hf, left, right, collar⟩ := exists_isPreimageFunctor_iff.1 ⟨P, c, h⟩
  obtain ⟨-, -, -, -, hW, hU, rfl, -⟩ := h
  have h : GluedExcision.IsMemberGluing (P := finitaryClass n)
      (M := ⟨TopCat.of W, hW⟩) f := ⟨hf, left, right, collar⟩
  let e : (h.height ⁻¹' interior univ) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × interior (univ : Set ℝ) :=
    ((Homeomorph.setCongr (by rw [interior_univ, preimage_univ])).trans
      (Homeomorph.Set.univ _)).trans ((Homeomorph.refl _).prodCongr
        ((Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr interior_univ.symm)))
  obtain ⟨P₀, c₀, h₀⟩ := exists_isPreimageFunctor ordConnected_univ nontrivial_univ
    (fun _ => mem_univ _) hf.2.2.1 e (fun _ => rfl) collar fun _ => h.mem_preimage_height
  refine ⟨P₀, c₀, h₀, ?_⟩
  obtain ⟨-, -, -, -, -, -, rfl, -⟩ := h₀
  exact h.isModulePair (V := (GluedMfldOp.{u} n).1) (q := (GluedMfldOp.{u} n).2)
    (F := 𝟙 (GluedMfldOp.{u} n).1) ⟨Category.id_comp _, fun _ he => he⟩

end CollarGluing

/-- Example: the circle, cut into two arcs by its height function.  The preimage functor sends
`[-1, 1)` to the circle without its highest point, and `(-1, 1]` to the circle without its lowest
point. -/
theorem exists_isPreimageFunctor_circleHeight :
    ∃ P c, IsPreimageFunctor 1 (Icc (-1 : ℝ) 1) circleHeight P c ∧
      (∃ M : GluedMfld.{0} 1, P.app _ (IntervalOp.pt isDiscLike_Ico) = (GluedMfldOp.pt M).1 ∧
        M.1 = TopCat.of ({((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ : Set (AddCircle (1 : ℝ)))) ∧
      ∃ M : GluedMfld.{0} 1, P.app _ (IntervalOp.pt isDiscLike_Ioc) = (GluedMfldOp.pt M).1 ∧
        M.1 = TopCat.of ({(0 : AddCircle (1 : ℝ))}ᶜ : Set (AddCircle (1 : ℝ))) := by
  obtain ⟨hf, h₁, h₂, -⟩ := isCollarGluing_circleHeight
  obtain ⟨left, right, collar⟩ := isFinitaryManifold_circleHeight_preimage
  obtain ⟨P, c, h⟩ := exists_isPreimageFunctor_iff.2 ⟨hf, isGluedManifold_one_iff.2 left,
    isGluedManifold_one_iff.2 right, isGluedManifold_one_iff.2 collar⟩
  obtain ⟨M, hM, hPM⟩ := h.app_pt isDiscLike_Ico
  obtain ⟨N, hN, hPN⟩ := h.app_pt isDiscLike_Ioc
  exact ⟨P, c, h, ⟨M, hPM, hM.trans (by rw [h₁])⟩, N, hPN, hN.trans (by rw [h₂])⟩

section NonExamples

variable {n : ℕ} {W : Type u} [TopologicalSpace W] [Nonempty W]
  {P : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ (GluedMfldOp.{u} n).1}
  {c c' : nerve (IntervalOp.Disc.{u} (Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1}

/-- The preimages of the disks in `[-1, 1]` cover the manifold. -/
theorem IsPreimageFunctor.exists_nonempty {f : C(W, ℝ)}
    (h : IsPreimageFunctor n (Icc (-1 : ℝ) 1) f P c) :
    ∃ (U : Set ℝ) (hU : IntervalOp.IsDiscLike (Icc (-1 : ℝ) 1) U) (M : GluedMfld.{u} n),
      P.app _ (IntervalOp.pt hU) = (GluedMfldOp.pt M).1 ∧ Nonempty M := by
  obtain ⟨x⟩ := ‹Nonempty W›
  rcases lt_or_ge (f x) 1 with hx | hx
  · obtain ⟨M, hM, hP⟩ := h.app_pt isDiscLike_Ico
    exact ⟨_, _, M, hP, by rw [hM]; exact ⟨⟨x, (h.2.2.1 x).1, hx⟩⟩⟩
  · obtain ⟨M, hM, hP⟩ := h.app_pt isDiscLike_Ioc
    exact ⟨_, _, M, hP, by rw [hM]; exact ⟨⟨x, by linarith, (h.2.2.1 x).2⟩⟩⟩

/-- Non-example: the preimage functor of the constant function `-1` on a manifold, which sends
`[-1, 1)` to the whole manifold, is not that of the constant function `1`. -/
theorem IsPreimageFunctor.not_isPreimageFunctor_const_one
    (h : IsPreimageFunctor n (Icc (-1 : ℝ) 1) (ContinuousMap.const W (-1 : ℝ)) P c) :
    ¬ IsPreimageFunctor n (Icc (-1 : ℝ) 1) (ContinuousMap.const W (1 : ℝ)) P c' := by
  intro h'
  obtain ⟨x⟩ := ‹Nonempty W›
  obtain ⟨M, hM, hP⟩ := h.app_pt isDiscLike_Ico
  obtain ⟨N, hN, hP'⟩ := h'.app_pt isDiscLike_Ico
  obtain rfl : M = N := congrFun (eq_of_heq (Sigma.mk.inj
    (congrArg OperadicNerve.family (hP.symm.trans hP'))).2) (0 : Fin 1)
  have hne := congrArg (fun X : TopCat.{u} => Nonempty X) (hM.symm.trans hN)
  obtain ⟨z⟩ : Nonempty (ContinuousMap.const W (1 : ℝ) ⁻¹' Ico (-1 : ℝ) 1) :=
    hne ▸ (⟨⟨x, left_mem_Ico.2 (by norm_num)⟩⟩ :
      Nonempty (ContinuousMap.const W (-1 : ℝ) ⁻¹' Ico (-1 : ℝ) 1))
  exact lt_irrefl _ z.2.2

end NonExamples

/-- Non-example: an infinite discrete space is not a finitary manifold of dimension `0`, and no
function on it has a preimage functor. -/
theorem not_exists_isPreimageFunctor_nat (f : C(ℕ, ℝ)) (J : Set ℝ) :
    ¬ ∃ P c, IsPreimageFunctor 0 J f P c := fun ⟨_, _, h⟩ =>
  not_finite_iff_infinite.2 inferInstance (isGluedManifold_zero_iff.1 h.2.2.2.2.1).1

/-- Non-example: the function that collapses the interval `[0, 1]` of the line to a point is no
bundle, and has no preimage functor.  To be locally constant is less: the preimages of disks under
this function are so. -/
theorem not_exists_isPreimageFunctor_collapse :
    (¬ ∃ P c,
      IsPreimageFunctor 1 univ ⟨fun x : ℝ => min x 0 + max (x - 1) 0, by fun_prop⟩ P c) ∧
    ∃ hf, IntervalOp.IsLocallyConstant univ
      (preimageMap (n := 1) ⟨fun x : ℝ => min x 0 + max (x - 1) 0, by fun_prop⟩ hf) := by
  constructor
  · rintro ⟨P, c, h⟩
    have h := (IsCollarGluing.isManifold_zero_iff.1 (h.isManifold_level (t := 0) (by simp))).2
    have hsub : Icc (0 : ℝ) 1 ⊆ collapse ⁻¹' {0} := fun x hx => by simp [collapse, hx.1, hx.2]
    exact absurd (Cardinal.Real.Icc_countable_iff.1 ((countable_coe_iff.1 h).mono hsub))
      (by norm_num)
  · exact ⟨fun _ => isGluedManifold_preimage_collapse, isLocallyConstant_collapse
      (.disks 1 (((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.trans (Homeomorph.uniqueProd (Fin 1) _).symm))⟩

end ComparisonTheorems.IntervalModules

namespace Supplements

universe u

open CategoryTheory Simplicial MonoidalCategory FactorizationHomology FurtherTheory
  ComparisonTheorems.IntervalModules

section

variable {n : ℕ} {J : Set ℝ} {W : Type u} [TopologicalSpace W] {f : C(W, ℝ)}
  {P : (IntervalOp.{u} J).1 ⟶ (GluedMfldOp.{u} n).1}
  {c : nerve (IntervalOp.Disc.{u} J) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1}

/-- **The preimage functor is locally constant**: it sends isotopy equivalences to equivalences, and
so it factors through the ∞-category of disks in `J`.  This follows from the bundle over the
interior of `J`. -/
theorem isLocallyConstant_of_isPreimageFunctor (h : IsPreimageFunctor n J f P c) :
    IntervalOp.IsLocallyConstant J P := by
  obtain ⟨hJ, -, hfJ, hb, hW, hf, rfl, -⟩ := h
  exact isLocallyConstant_preimageMap hJ hfJ
    (fun t => let ⟨Y, _, e, _, ht⟩ := hb t; ⟨Y, _, e, ht⟩) hW hf

/-- Non-example: a point is no interval, and no function has a preimage functor from its disks. -/
theorem not_isPreimageFunctor_singleton {a : ℝ}
    {P : (IntervalOp.{u} {a}).1 ⟶ (GluedMfldOp.{u} n).1}
    {c : nerve (IntervalOp.Disc.{u} {a}) ⊗ Δ[1] ⟶ (GluedMfldOp.{u} n).1} :
    ¬ IsPreimageFunctor n {a} f P c := fun h =>
  Set.not_nontrivial_singleton h.2.1

end

end Supplements
