import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration.Witnesses.DualityData
import Canon.Models.OrderNerve
import Canon.Models.GrothPoset
import Canon.Models.PosetalReflection
import Mathlib.CategoryTheory.Category.RelCat

namespace SSet.CocartesianFibrationSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AdditionalLemmas AdditionalLemmas.DualityDataSanity

/-- The hom-categories of the homotopy 2-category `QCat`. -/
local instance homCategoryQCat (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- Every edge is coCartesian for an identity map. -/
theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e := by
  intro n σ τ _ sq
  exact ⟨⟨{ l := τ
            fac_left := by simpa only [Category.comp_id] using sq.w.symm
            fac_right := by simp only [Category.comp_id] }⟩⟩

/-- An identity map is a coCartesian fibration (the lift of `g` is `g`). -/
theorem isCocartesianFibration_id (X : SSet.{u}) : IsCocartesianFibration (𝟙 X) :=
  ⟨innerFibrations.id_mem X, fun _ g h => ⟨g, h, rfl, isCocartesianEdge_id g⟩⟩

/-- The chosen lift of `g` lies over `g`. Catches a lift that is not taken from the
coCartesian-lift clause (e.g. the degenerate edge at `x`).
Catalogue: qt-not-f-c-codomain-of-a-cocartesian-lift. -/
theorem app_cocartesianLift {C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (x : C _⦋0⦌) (g : D _⦋1⦌) (h : D.δ 1 g = p.app _ x) :
    p.app _ (cocartesianLift hp x g h) = g :=
  (hp.2 x g h).choose_spec.2.1

/-- `g_!x` lies over the target of `g`. Catches `g_!x` taken as the source of the lift (which
lies over the source of `g`) or a lift not over `g`.
Catalogue: qt-not-f-c-codomain-of-a-cocartesian-lift. -/
theorem app_cocartesianPushforward {C D : SSet.{u}} {p : C ⟶ D} (hp : IsCocartesianFibration p)
    (x : C _⦋0⦌) (g : D _⦋1⦌) (h : D.δ 1 g = p.app _ x) :
    p.app _ (cocartesianPushforward hp x g h) = D.δ 0 g := by
  have hf : p.app _ (cocartesianLift hp x g h) = g := (hp.2 x g h).choose_spec.2.1
  have hn := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (n := 0) 0).op)
    (cocartesianLift hp x g h)
  exact hn.trans (congrArg (D.δ 0) hf)

/-- Degenerate case: for the identity fibration, `g_!x` is the target of `g`. Catches the
source/target confusion on the one fibration where every lift is `g` itself.
Catalogue: qt-not-f-c-codomain-of-a-cocartesian-lift. -/
theorem cocartesianPushforward_id {X : SSet.{u}} (x : X _⦋0⦌) (g : X _⦋1⦌)
    (h : X.δ 1 g = x) :
    cocartesianPushforward (isCocartesianFibration_id X) x g h = X.δ 0 g :=
  app_cocartesianPushforward (isCocartesianFibration_id X) x g h

/-- The discrete simplicial set on `Bool`. -/
abbrev discreteBool : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)

/-- The edges `0 → 1` and `0 → 0` of `Δ[1]` share their source. -/
theorem stdSimplex_δ_one_comp_const_zero :
    SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
      SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id, CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext i : 3
  fin_cases i; rfl

/-- The horn `Λ[2, 0] → Δ[1]` with edges `01 ↦ (0 → 1)` and `02 ↦ (0 → 0)`. -/
noncomputable def hornTwoZeroOne : (Λ[2, 0] : SSet.{u}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0))
    stdSimplex_δ_one_comp_const_zero

/-- The horn `hornTwoZeroOne` has no filler (vertices `0, 1, 0` are not monotone). -/
theorem not_exists_fill_hornTwoZeroOne :
    ¬ ∃ σ : Δ[2] ⟶ (Δ[1] : SSet.{u}), hornTwoZeroOne = Λ[2, 0].ι ≫ σ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.map_surjective σ
  have h₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  have h₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) stdSimplex_δ_one_comp_const_zero.{u}
  rw [← hornTwoZeroOne, hσ, horn.ι_ι_assoc, CosimplicialObject.δ] at h₁ h₂
  erw [← Functor.map_comp] at h₁ h₂
  rw [← SSet.stdSimplex.map_id] at h₁
  have e₁ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₁)
  have e₂ := congrArg (fun g ↦ g.toOrderHom 1) (SSet.stdSimplex.map_injective h₂)
  have hm := f.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp only [Nat.reduceAdd, Fin.isValue, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, SimplexCategory.Hom.toOrderHom_mk, OrderHom.id_coe, id_eq,
    SimplexCategory.const_apply] at e₁ e₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at e₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at e₂
  rw [e₁, e₂] at hm
  exact absurd hm (by decide)

/-- The diagonal edge `(0 → 1, 0 → 1)` of `Δ¹ × Δ¹` is not coCartesian for the first
projection: the horn with edges `(0 → 1, 0 → 1)` and `(0 → 1, 0 → 0)` has no filler. -/
theorem not_isCocartesianEdge_fst_diagonal :
    ¬ IsCocartesianEdge (fst (Δ[1] : SSet.{u}) Δ[1])
      (yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]))) := by
  intro hc
  have hw : SSet.stdSimplex.{u}.δ (1 : Fin 2) ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) =
      SSet.stdSimplex.δ 1 ≫
        lift (𝟙 Δ[1]) (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)) := by
    rw [comp_lift, comp_lift, stdSimplex_δ_one_comp_const_zero]
  have he : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (fst _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1)) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, lift_fst, CosimplicialObject.δ]
      erw [← Functor.map_comp]
      rw [← SSet.stdSimplex.map_id]
      congr 1
      ext i : 3
      fin_cases i <;> rfl⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ _
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc]) sq
  refine not_exists_fill_hornTwoZeroOne ⟨l ≫ snd _ _, ?_⟩
  rw [← Category.assoc, hl]
  apply horn₂₀.isPushout.hom_ext
  · rw [horn₂₀.isPushout.inl_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inl_desc, lift_snd]
  · rw [horn₂₀.isPushout.inr_desc_assoc, hornTwoZeroOne, horn₂₀.isPushout.inr_desc, lift_snd]

/-- The edge `a → b` of `Δ[1]` starts at `a`. -/
theorem δ_one_edge (a b : Fin 2) (h : a ≤ b) :
    (Δ[1] : SSet.{u}).δ 1 (stdSimplex.edge 1 a b h) = stdSimplex.obj₀Equiv.symm a :=
  stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- The edge `a → b` of `Δ[1]` ends at `b`. -/
theorem δ_zero_edge (a b : Fin 2) (h : a ≤ b) :
    (Δ[1] : SSet.{u}).δ 0 (stdSimplex.edge 1 a b h) = stdSimplex.obj₀Equiv.symm b :=
  stdSimplex.ext _ _ fun i => by fin_cases i; rfl

/-- `Δ[1]` has no edge from `1` to `0`. -/
theorem not_exists_edge_stdSimplex_one_one_zero :
    ¬ ∃ e : (Δ[1] : SSet.{u}) _⦋1⦌, (Δ[1] : SSet.{u}).δ 1 e = stdSimplex.obj₀Equiv.symm 1 ∧
      (Δ[1] : SSet.{u}).δ 0 e = stdSimplex.obj₀Equiv.symm 0 := by
  rintro ⟨e, h1, h0⟩
  have a1 := congrArg (fun v => stdSimplex.obj₀Equiv v) h1
  have a0 := congrArg (fun v => stdSimplex.obj₀Equiv v) h0
  simp only [Equiv.apply_symm_apply] at a1 a0
  have hm := stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  change e 0 = 1 at a1
  change e 1 = 0 at a0
  simp only [a1, a0] at hm
  exact absurd hm (by decide)

/-- Non-instance: on `Δ¹ = {0 < 1}` with `μ = fst`, no `DualityData` has unit `1`, since the
coevaluation of `0` would be an edge `1 → μ(0, 0^∨) = 0`. Catches duality data whose
coevaluation runs the wrong way (`X ⊗ X^∨ → 1`) or whose edges are unconstrained.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem not_exists_dualityData_stdSimplex_one_fst :
    ¬ ∃ E : DualityData (Δ[1] : SSet.{u}) (fst _ _), E.unit = stdSimplex.obj₀Equiv.symm 1 := by
  rintro ⟨E, hE⟩
  exact not_exists_edge_stdSimplex_one_one_zero
    ⟨E.coev (stdSimplex.obj₀Equiv.symm 0), (E.coev_src _).trans hE, E.coev_tgt _⟩

/-- The quasi-category `N(0 < 1)`, the nerve of the poset `Fin 2`, as an object of the
homotopy 2-category `QCat`. -/
noncomputable def nerveFinTwo : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

/-- The transport of `M` along an edge `s` of `Δ[1]`: the monotone map
`i ↦ max i (s 1 - s 0)` of `Fin 2`, the identity on the degenerate edges (`s 1 - s 0 = 0`) and
the constant functor at `1` on the edge `0 → 1`. -/
def edgeTransport (s : (Δ[1] : SSet.{0}) _⦋1⦌) : Fin 2 ⥤ Fin 2 :=
  (show Monotone fun i : Fin 2 => max i (s 1 - s 0) from
    fun _ _ h => max_le (h.trans (le_max_left _ _)) (le_max_right _ _)).functor

/-- On the nondegenerate edge `0 → 1`, the transport sends `0` to `1`: it is not the identity.
Catalogue: qt-con-grothendieck-construction. -/
theorem edgeTransport_edge_zero_one_obj_zero :
    (edgeTransport (stdSimplex.edge 1 0 1 (by decide))).obj 0 = 1 := by
  decide

/-- On the degenerate edge at `0`, the transport is the identity on `0`.
Catalogue: qt-con-grothendieck-construction. -/
theorem edgeTransport_edge_zero_zero_obj_zero :
    (edgeTransport (stdSimplex.edge 1 0 0 le_rfl)).obj 0 = 0 := by
  decide

/-- The functors `edgeTransport` of the first two edges of a triangle compose to that of the
third. -/
theorem edgeTransport_comp : ∀ a b c i : Fin 2, a ≤ b → b ≤ c →
    max (max i (b - a)) (c - b) = max i (c - a) := by
  decide

/-- Example: the functor on `Δ¹` that sends both vertices to `N(0 < 1)` and the edge `0 → 1` to the
functor constant at `1`. -/
noncomputable def catValuedFunctorFinTwo : CatValuedFunctor (Δ[1] : SSet.{0}) where
  obj _ := nerveFinTwo
  map s := ObjectProperty.homMk (nerveMap (edgeTransport s))
  isFunctor := .of_const _
    (fun x => ObjectProperty.hom_ext _ (Canon.Models.GrothPoset.nerve_hom_ext _ _ fun n y k => by
      change max (y.obj k) (x 0 - x 0) = y.obj k
      rw [sub_self]
      exact max_eq_left (Fin.zero_le _)))
    fun σ => ObjectProperty.hom_ext _ (Canon.Models.GrothPoset.nerve_hom_ext _ _ fun n y k =>
      edgeTransport_comp (σ 0) (σ 1) (σ 2) (y.obj k) (stdSimplex.monotone_apply σ (by decide))
        (stdSimplex.monotone_apply σ (by decide)))

/-- Identification: `M(X) = N(0 < 1)` for every vertex `X`.
Catalogue: qt-con-grothendieck-construction. -/
theorem catValuedFunctorFinTwo_obj (X : (Δ[1] : SSet.{0}) _⦋0⦌) :
    catValuedFunctorFinTwo.obj X = nerveFinTwo :=
  rfl

/-- At the term: `M(0 → 1)` of `catValuedFunctorFinTwo` sends the vertex `0` to `1`, so it is not
the identity.
Catalogue: qt-con-grothendieck-construction. -/
theorem catValuedFunctorFinTwo_map_app :
    (((catValuedFunctorFinTwo.map (stdSimplex.edge 1 0 1 (by decide))).hom.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (0 : Fin 2)) : ComposableArrows (Fin 2) 0).obj 0) = 1 := by
  decide

/-- A natural transformation between functors to the nerve of a preorder raises values. -/
theorem le_of_twoCell {A B : QCat.{u}} (hB : AdditiveInvariantSanity.Pos.Posetal B.obj)
    {f g : A ⟶ B} (α : f ⟶ g) (a : A.obj _⦋0⦌) : hB.le (f.hom.app _ a) (g.hom.app _ a) := by
  let P := AdditiveInvariantSanity.Pos.ihomPosetal hB A.obj
  let W : MorphismProperty ((truncation 2).obj ((ihom A.obj).obj B.obj)).HomotopyCategory :=
    fun x y _ => P.le x.as.as y.as.as
  have : W.IsMultiplicative :=
    { id_mem := fun _ => P.le_refl _
      comp_mem := fun _ _ h h' => P.le_trans _ _ _ h h' }
  have hW := Truncated.HomotopyCategory.morphismProperty_eq_top (W := W) fun e => P.le_of_edge e
  have h : W (CatEnrichedOrdinary.Hom.base α) := by rw [hW]; trivial
  exact h a

/-- The functor of `N(0 < 1)` that is constant at `1`. -/
noncomputable def constOne : nerveFinTwo ⟶ nerveFinTwo :=
  ObjectProperty.homMk (nerveMap ((Functor.const (Fin 2)).obj 1))

/-- The functor constant at `1` is not isomorphic to the identity of `N(0 < 1)`. -/
theorem isEmpty_constOne_iso_id : IsEmpty (constOne ≅ 𝟙 nerveFinTwo) :=
  ⟨fun i => absurd (le_of_twoCell (AdditiveInvariantSanity.Pos.nervePosetal (Fin 2)) i.hom
    (ComposableArrows.mk₀ (0 : Fin 2))) (show ¬ (1 : Fin 2) ≤ 0 by decide)⟩

/-- Non-example: on a point, the identity cannot go to the functor of `N(0 < 1)` constant at `1`.
Catches a functor that need not preserve identities. -/
theorem not_isFunctorUpToIso_point : ¬ AdditionalLemmas.IsFunctorUpToIso (B := (Δ[0] : SSet.{0}))
    (obj := fun _ => nerveFinTwo) fun _ => constOne := fun h =>
  let ⟨i⟩ := h.1 (stdSimplex.obj₀Equiv.symm 0)
  isEmpty_constOne_iso_id.false
    (eqToIso (AdditionalLemmas.edgeFunctor_of_const (B := Δ[0]) (fun _ => constOne) _).symm ≪≫ i)

/-- Non-example: on a triangle, the edge from `0` to `1` cannot go to the functor of `N(0 < 1)`
constant at `1` while the other edges go to the identity. Catches a functor that need not preserve
composites. -/
theorem not_isFunctorUpToIso_triangle : ¬ AdditionalLemmas.IsFunctorUpToIso (B := (Δ[2] : SSet.{0}))
    (obj := fun _ => nerveFinTwo) fun s => if s 0 = 0 ∧ s 1 = 1 then constOne else 𝟙 _ := by
  intro H
  obtain ⟨x, y, z, f, g, h, σ, hσ⟩ :=
    Edge.CompStruct.exists_of_simplex (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) : (Δ[2] : SSet.{0}) _⦋2⦌)
  obtain ⟨i⟩ := H.2 σ
  have h2 := σ.d₂
  have h0 := σ.d₀
  have h1 := σ.d₁
  rw [hσ] at h2 h0 h1
  refine isEmpty_constOne_iso_id.false (eqToIso ?_ ≪≫ i ≪≫ eqToIso ?_)
  · refine Eq.symm ((congrArg₂ (· ≫ ·) (AdditionalLemmas.edgeFunctor_of_const (B := Δ[2]) _ f)
      (AdditionalLemmas.edgeFunctor_of_const (B := Δ[2]) _ g)).trans ?_)
    rw [← h2, ← h0]
    exact Category.comp_id _
  · refine (AdditionalLemmas.edgeFunctor_of_const (B := Δ[2]) _ h).trans ?_
    rw [← h1]
    rfl

/-- A functor to infinity-categories sends equivalences to equivalences. -/
theorem exists_inverse_map {B : SSet.{u}} (M : CatValuedFunctor B) {x y : B _⦋0⦌} {e : Edge x y}
    (I : e.InvStruct) : ∃ f : M.obj y ⟶ M.obj x,
      Nonempty (AdditionalLemmas.edgeFunctor M.map e ≫ f ≅ 𝟙 (M.obj x)) ∧
        Nonempty (f ≫ AdditionalLemmas.edgeFunctor M.map e ≅ 𝟙 (M.obj y)) :=
  let ⟨hid, hcomp⟩ := M.isFunctor
  ⟨AdditionalLemmas.edgeFunctor M.map I.inv,
    (hcomp I.homInvId).map2 Iso.trans (hid x), (hcomp I.invHomId).map2 Iso.trans (hid y)⟩

/-- Example: a functor `F` from a category to quasi-categories gives a functor on its nerve. -/
def catValuedFunctorOfFunctor {C : Type u} [Category.{u} C] (F : C ⥤ QCat.{u}) :
    CatValuedFunctor (nerve C) where
  obj x := F.obj (x.obj 0)
  map s := F.map (s.map' 0 1)
  isFunctor := by
    constructor
    · exact fun x => ⟨eqToIso ((Category.id_comp _).trans ((Category.comp_id _).trans
        ((congrArg F.map (x.map_id 0)).trans (F.map_id _))))⟩
    · rintro x y z ⟨f, rfl, rfl⟩ ⟨g, hg, rfl⟩ ⟨h, hh, hh'⟩ ⟨σ, h2, h0, h1⟩
      change (nerve C).δ 2 σ = f at h2
      change (nerve C).δ 0 σ = g at h0
      change (nerve C).δ 1 σ = h at h1
      subst h2 h0 h1
      refine ⟨eqToIso ?_⟩
      refine (congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _))
        ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (F.map_comp _ _).symm.trans (congrArg F.map (σ.map'_comp 0 1 2).symm)

/-- The quasi-categories `N([n])`, `[n] = {0 ≤ i ≤ n}`, with the inclusions `[m] ⊆ [n]`. -/
def segmentFunctor : ℕ ⥤ QCat.{0} where
  obj n := Canon.Models.OrderNerve.posetQCat {i : ℕ // i ≤ n}
  map {m n} f := ObjectProperty.homMk (nerveMap (show Monotone
    (fun i : {i : ℕ // i ≤ m} => (⟨i.1, i.2.trans (leOfHom f)⟩ : {i : ℕ // i ≤ n})) from
      fun _ _ h => h).functor)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Example: the functor on `N(ℕ)` with values `N([n])` sends an edge `m → n` to the inclusion. -/
theorem catValuedFunctorOfFunctor_segmentFunctor_map_app (s : (nerve ℕ) _⦋1⦌)
    (η : ComposableArrows {i : ℕ // i ≤ ((nerve ℕ).δ 1 s).obj 0} 0) :
    ((((catValuedFunctorOfFunctor segmentFunctor).map s).hom.app (op ⦋0⦌) η :
      ComposableArrows {i : ℕ // i ≤ ((nerve ℕ).δ 0 s).obj 0} 0).obj 0).1 = (η.obj 0).1 :=
  rfl

/-- The projection `N(a → c ← b) → N(0 < 1)`, `a, b ↦ 0`, `c ↦ 1`, is a coCartesian fibration.
Its fibres are `{a, b}` over `0` and `{c}` over `1`; the lifts of `0 → 1` are `a → c` and `b → c`,
and every edge is coCartesian.
Catalogue: qt-con-grothendieck-construction. -/
theorem isCocartesianFibration_cylinderProj :
    IsCocartesianFibration (nerveMap Canon.Models.GrothPoset.cylinderProj) :=
  ⟨Canon.Models.GrothPoset.innerFibration_cylinderProj.mem, fun x g h =>
    let ⟨f, hf, hg⟩ := Canon.Models.GrothPoset.exists_lift_cylinderProj x g h
    ⟨f, hf, hg, fun _ _ _ _ sq => Canon.Models.GrothPoset.hasLift_cylinderProj sq⟩⟩

section CospanGroth

open Canon.Models.GrothPoset in
attribute [local instance] isThin_fibProp in
/-- The full subcategories `{a, b}` over `0` and `{c}` over `1` of the cospan `a → c ← b`,
with the functor from the first to the second. -/
noncomputable def cospanFunctor : Fin 2 ⥤ QCat.{0} where
  obj i := ⟨nerve (fibProp i).FullSubcategory, inferInstance⟩
  map f := ObjectProperty.homMk (nerveMap (pushFunctor (leOfHom f)))
  map_id i := ObjectProperty.hom_ext _ (nerve_hom_ext _ _ fun n x k =>
    ObjectProperty.FullSubcategory.ext (by
      have h := (x.obj k).property
      change push i (x.obj k).obj = (x.obj k).obj
      generalize (x.obj k).obj = X at h ⊢
      fin_cases i
      · exact if_neg (by decide)
      · exact (push_one X).trans ((cylinderProj_fibres.2 X).1 h).symm))
  map_comp {i j l} f g := ObjectProperty.hom_ext _ (nerve_hom_ext _ _ fun n x k =>
    ObjectProperty.FullSubcategory.ext (by
      have h := leOfHom g
      change push l (x.obj k).obj = push l (push j (x.obj k).obj)
      unfold push
      split_ifs with h1 h2
      · rfl
      · omega
      · rfl))

/-- Example: the functor on `N(0 < 1)` with `M(0) = {a, b}` and `M(1) = {c}`. -/
noncomputable def cospanCatValuedFunctor : CatValuedFunctor (nerve (Fin 2)) :=
  catValuedFunctorOfFunctor cospanFunctor

/-- The nondegenerate edge `0 → 1` of `N(0 < 1)`. -/
def edgeZeroOne : (nerve (Fin 2)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (Fin.zero_le 1))

/-- Identification: `M(x)` is the nerve of the full subcategory of the cospan lying over `x`;
the objects over `0` are `a` and `b`, the one over `1` is `c`.
Catalogue: qt-con-grothendieck-construction. -/
theorem cospanCatValuedFunctor_obj (x : (nerve (Fin 2)) _⦋0⦌) :
    (cospanCatValuedFunctor.obj x).obj =
      nerve (Canon.Models.GrothPoset.fibProp (x.obj 0)).FullSubcategory ∧
    (∀ X, Canon.Models.GrothPoset.fibProp 0 X ↔ X ≠ Limits.WalkingCospan.one) ∧
    (∀ X, Canon.Models.GrothPoset.fibProp 1 X ↔ X = Limits.WalkingCospan.one) :=
  ⟨rfl, Canon.Models.GrothPoset.cylinderProj_fibres⟩

/-- Identification: on vertices, `M(0 → 1)` sends every object of `{a, b}` to `c`.
Catalogue: qt-con-grothendieck-construction. -/
theorem cospanCatValuedFunctor_map_app
    (η : (cospanCatValuedFunctor.obj ((nerve (Fin 2)).δ 1 edgeZeroOne)).obj _⦋0⦌) :
    (((cospanCatValuedFunctor.map edgeZeroOne).hom.app _ η :
      ComposableArrows (Canon.Models.GrothPoset.fibProp 1).FullSubcategory 0).obj 0).obj =
      Limits.WalkingCospan.one :=
  Canon.Models.GrothPoset.push_one (η.obj 0).obj

/-- Separation: `M(0 → 1)` of `cospanCatValuedFunctor` is not injective on vertices (`a` and `b`
both go to `c`), so `M` has a transport that is not an identity.
Catalogue: qt-con-grothendieck-construction. -/
theorem cospanCatValuedFunctor_map_not_injective :
    ¬ Function.Injective ((cospanCatValuedFunctor.map edgeZeroOne).hom.app (op ⦋0⦌)) := by
  intro h
  have hab := h (a₁ := ComposableArrows.mk₀ ⟨Limits.WalkingCospan.left, rfl⟩)
    (a₂ := ComposableArrows.mk₀ ⟨Limits.WalkingCospan.right, rfl⟩)
    (ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext rfl))
  have := congrArg
    (fun y : ComposableArrows (Canon.Models.GrothPoset.fibProp 0).FullSubcategory 0 =>
      (y.obj 0).obj) hab
  exact nomatch this

/-- Separation: `M` is not constant: `M(0)` has the two distinct vertices `a` and `b`, while any
two vertices of `M(1)` are equal.
Catalogue: qt-con-grothendieck-construction. -/
theorem cospanCatValuedFunctor_obj_vertices :
    (∃ η η' : (cospanCatValuedFunctor.obj (ComposableArrows.mk₀ 0)).obj _⦋0⦌, η ≠ η') ∧
      ∀ η η' : (cospanCatValuedFunctor.obj (ComposableArrows.mk₀ 1)).obj _⦋0⦌, η = η' := by
  refine ⟨⟨ComposableArrows.mk₀ ⟨Limits.WalkingCospan.left, rfl⟩,
    ComposableArrows.mk₀ ⟨Limits.WalkingCospan.right, rfl⟩, fun h => ?_⟩, fun η η' => ?_⟩
  · have := congrArg
      (fun y : ComposableArrows (Canon.Models.GrothPoset.fibProp 0).FullSubcategory 0 =>
        (y.obj 0).obj) h
    exact nomatch this
  · refine ComposableArrows.ext₀ (ObjectProperty.FullSubcategory.ext ?_)
    exact ((Canon.Models.GrothPoset.cylinderProj_fibres.2 _).1 (η.obj 0).property).trans
      ((Canon.Models.GrothPoset.cylinderProj_fibres.2 _).1 (η'.obj 0).property).symm

end CospanGroth

/-- An edge of `N(C)` is coCartesian for the nerve of a functor `F` between thin
categories when it is coCartesian in the 1-categorical sense: every arrow from its source to `z`
whose image factors through the image of its target factors through its target. -/
theorem isCocartesianEdge_nerveMap {C D : Type} [Category.{0} C] [Quiver.IsThin C]
    [Category.{0} D] [Quiver.IsThin D] (F : C ⥤ D) (e : (nerve C) _⦋1⦌)
    (he : ∀ z : C, Nonempty (e.obj 0 ⟶ z) → Nonempty (F.obj (e.obj 1) ⟶ F.obj z) →
      Nonempty (e.obj 1 ⟶ z)) :
    IsCocartesianEdge (nerveMap F) e := by
  intro n σ τ h sq
  have e0 : e.obj 0 = (σ.app (op ⦋0⦌) (horn.const n 0 0 (op ⦋0⦌))).obj 0 :=
    (congrArg (fun y : ComposableArrows C 1 => y.obj 0) h).symm.trans
      ((Canon.Models.GrothPoset.app_obj σ _ 0).trans (congrArg
        (fun y => (σ.app (op ⦋0⦌) y : ComposableArrows C 0).obj 0)
        (Canon.Models.GrothPoset.horn_map_const _ 0)))
  have e1 : e.obj 1 = (σ.app (op ⦋0⦌) (horn.const n 0 1 (op ⦋0⦌))).obj 0 :=
    (congrArg (fun y : ComposableArrows C 1 => y.obj 1) h).symm.trans
      ((Canon.Models.GrothPoset.app_obj σ _ 1).trans (congrArg
        (fun y => (σ.app (op ⦋0⦌) y : ComposableArrows C 0).obj 0)
        (Canon.Models.GrothPoset.horn_map_const _ 1)))
  refine Canon.Models.GrothPoset.hasLift_leftHorn F sq fun z h0 h1 => ?_
  rw [← e0] at h0
  rw [← e1] at h1 ⊢
  exact he z h0 h1

section ThreeGroth

open Canon.Models.GrothPoset (threeProj threeProjFun)

/-- The edge `i → j` of `N(0 < 1 < 2)`. -/
def threeEdge (i j : Fin 3) (h : i ≤ j) : (nerve (Fin 3)) _⦋1⦌ :=
  ComposableArrows.mk₁ (homOfLE h)

/-- The edge `0 → 1` of `N(0 < 1 < 2)` is coCartesian for the projection to `N(0 < 1)`.
Catches a coCartesian clause that no edge over a nondegenerate edge can meet.
Catalogue: qt-con-grothendieck-construction. -/
theorem isCocartesianEdge_threeProj_zero_one :
    IsCocartesianEdge (nerveMap threeProj) (threeEdge 0 1 (by decide)) :=
  isCocartesianEdge_nerveMap threeProj _ fun z _ ⟨g⟩ => ⟨homOfLE (by
    have h : threeProjFun 1 ≤ threeProjFun z := leOfHom g
    change (1 : Fin 3) ≤ z
    revert h
    fin_cases z <;> decide)⟩

/-- The edge `0 → 2` of `N(0 < 1 < 2)`, over the same edge `0 → 1` of `N(0 < 1)`, is not
coCartesian: the horn `Λ[2, 0]` with edges `0 → 2` and `0 → 1`, over the simplex `0 ≤ 1 ≤ 1`,
has no filler, since `2 ≤ 1` fails. Catches a coCartesian clause met by every edge.
Catalogue: qt-con-grothendieck-construction. -/
theorem not_isCocartesianEdge_threeProj_zero_two :
    ¬ IsCocartesianEdge (nerveMap threeProj) (threeEdge 0 2 (by decide)) := by
  intro hc
  have hw : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (threeEdge 0 2 (by decide)) =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (threeEdge 0 1 (by decide)) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k; rfl
  have he : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  let τ : Δ[2] ⟶ nerve (Fin 2) := yonedaEquiv.symm
    (ComposableArrows.mk₂ (homOfLE (Fin.zero_le 1)) (homOfLE (le_refl (1 : Fin 2))))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (nerveMap threeProj) τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k <;> rfl⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ τ
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]) sq
  have h1 := horn₂₀.isPushout.inl_desc _ _ hw
  have h2 := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, horn.ι_ι_assoc] at h1 h2
  have w1 : (stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 3) :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have w2 : (stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm (2 : Fin 3) :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have u1 := congrArg (fun φ => (yonedaEquiv φ : ComposableArrows (Fin 3) 1).obj 1) h1
  have u2 := congrArg (fun φ => (yonedaEquiv φ : ComposableArrows (Fin 3) 1).obj 1) h2
  simp only [Equiv.apply_symm_apply, Canon.Models.GrothPoset.yonedaEquiv_obj] at u1 u2
  have v1 : (yonedaEquiv l).obj 1 = 2 := by
    rw [Canon.Models.GrothPoset.yonedaEquiv_obj, ← w1]
    exact u1
  have v2 : (yonedaEquiv l).obj 2 = 1 := by
    rw [Canon.Models.GrothPoset.yonedaEquiv_obj, ← w2]
    exact u2
  have hm := (yonedaEquiv l).monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [v1, v2] at hm
  exact absurd hm (by decide)

/-- The projection `N(0 < 1 < 2) → N(0 < 1)` is a coCartesian fibration: the lift of `0 → 1`
from `0` is the edge `0 → 1`, and the lift of a degenerate edge is degenerate. With
`not_isCocartesianEdge_threeProj_zero_two`, the coCartesian clause selects some of the lifts of
`0 → 1` and not others.
Catalogue: qt-con-grothendieck-construction. -/
theorem isCocartesianFibration_threeProj : IsCocartesianFibration (nerveMap threeProj) :=
  ⟨(Canon.Models.GrothPoset.innerFibration_nerveMap threeProj).mem, fun x g h => by
    have h0 : g.obj 0 = threeProj.obj (x.obj 0) :=
      congrArg (fun y : ComposableArrows (Fin 2) 0 => y.obj 0) h
    have hm : g.obj 0 ≤ g.obj 1 := g.monotone (Fin.zero_le 1)
    have hx : min (x.obj 0).1 1 = (g.obj 0).1 := congrArg Fin.val h0.symm
    by_cases hg : g.obj 1 = g.obj 0
    · refine ⟨ComposableArrows.mk₁ (𝟙 (x.obj 0)), ComposableArrows.ext₀ rfl,
        Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => ?_,
        isCocartesianEdge_nerveMap _ _ fun _ h0 _ => h0⟩
      fin_cases k
      · exact h0.symm
      · exact (hg.trans h0).symm
    · have hx0 : x.obj 0 ≤ 1 := by omega
      refine ⟨ComposableArrows.mk₁ (homOfLE hx0), ComposableArrows.ext₀ rfl,
        Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => ?_,
        isCocartesianEdge_nerveMap _ _ fun z _ ⟨f⟩ => ⟨homOfLE ?_⟩⟩
      · fin_cases k
        · exact h0.symm
        · change threeProjFun 1 = g.obj 1
          apply Fin.ext
          change min 1 1 = (g.obj 1).1
          omega
      · have h : threeProjFun 1 ≤ threeProjFun z := leOfHom f
        change (1 : Fin 3) ≤ z
        revert h
        fin_cases z <;> decide⟩

end ThreeGroth

section ThreeMax

open Canon.Models.GrothPoset (threeProj threeProjFun)

/-- The edge `1 → 2` of `N(0 < 1 < 2)`, over the degenerate edge at `1` of `N(0 < 1)`, is not
coCartesian: the horn `Λ[2, 0]` with edges `1 → 2` and `1 → 1`, over the simplex `1 ≤ 1 ≤ 1`,
has no filler, since `2 ≤ 1` fails.
Catalogue: qt-def-symmetric-monoidal-cocartesian-fibration. -/
theorem not_isCocartesianEdge_threeProj_one_two :
    ¬ IsCocartesianEdge (nerveMap threeProj) (threeEdge 1 2 (by decide)) := by
  intro hc
  have hw : stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm (threeEdge 1 2 (by decide)) =
      stdSimplex.δ 1 ≫ yonedaEquiv.symm (threeEdge 1 1 (by decide)) := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k; rfl
  have he : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) = yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  let τ : Δ[2] ⟶ nerve (Fin 2) := yonedaEquiv.symm
    (ComposableArrows.mk₂ (homOfLE (le_refl (1 : Fin 2))) (homOfLE (le_refl (1 : Fin 2))))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (nerveMap threeProj) τ := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc]
      apply yonedaEquiv.injective
      exact Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by fin_cases k <;> rfl⟩
  obtain ⟨⟨l, hl, -⟩⟩ := hc 0 _ τ
    (by rw [he, ← yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply]) sq
  have h1 := horn₂₀.isPushout.inl_desc _ _ hw
  have h2 := horn₂₀.isPushout.inr_desc _ _ hw
  rw [← hl, horn.ι_ι_assoc] at h1 h2
  have w1 : (stdSimplex.δ (2 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 3) :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have w2 : (stdSimplex.δ (1 : Fin 3)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      stdSimplex.obj₀Equiv.symm (2 : Fin 3) :=
    stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have u1 := congrArg (fun φ => (yonedaEquiv φ : ComposableArrows (Fin 3) 1).obj 1) h1
  have u2 := congrArg (fun φ => (yonedaEquiv φ : ComposableArrows (Fin 3) 1).obj 1) h2
  simp only [Equiv.apply_symm_apply, Canon.Models.GrothPoset.yonedaEquiv_obj] at u1 u2
  have v1 : (yonedaEquiv l).obj 1 = 2 := by
    rw [Canon.Models.GrothPoset.yonedaEquiv_obj, ← w1]
    exact u1
  have v2 : (yonedaEquiv l).obj 2 = 1 := by
    rw [Canon.Models.GrothPoset.yonedaEquiv_obj, ← w2]
    exact u2
  have hm := (yonedaEquiv l).monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [v1, v2] at hm
  exact absurd hm (by decide)

/-- An edge of `N(0 < 1 < 2)` from `a` to `b` is coCartesian for the projection to
`N(0 < 1)` unless `(a, b)` is `(0, 2)` or `(1, 2)`. -/
theorem isCocartesianEdge_threeProj_of_ne (e : (nerve (Fin 3)) _⦋1⦌)
    (h : ¬ (e.obj 0 ≠ 2 ∧ e.obj 1 = 2)) : IsCocartesianEdge (nerveMap threeProj) e := by
  have key : ∀ a b z : Fin 3, ¬ (a ≠ 2 ∧ b = 2) → a ≤ b → a ≤ z →
      threeProjFun b ≤ threeProjFun z → b ≤ z := by decide
  exact isCocartesianEdge_nerveMap threeProj e fun z ⟨h0⟩ ⟨h1⟩ =>
    ⟨homOfLE (key _ _ z h (e.monotone (Fin.zero_le 1)) (leOfHom h0) (leOfHom h1))⟩

/-- A coCartesian edge of `N(0 < 1 < 2)` for the projection to `N(0 < 1)` is neither
`0 → 2` nor `1 → 2`. -/
theorem not_ne_two_of_isCocartesianEdge_threeProj (e : (nerve (Fin 3)) _⦋1⦌)
    (hc : IsCocartesianEdge (nerveMap threeProj) e) : ¬ (e.obj 0 ≠ 2 ∧ e.obj 1 = 2) := by
  rintro ⟨h0, h1⟩
  have key : ∀ a : Fin 3, a ≠ 2 → a = 0 ∨ a = 1 := by decide
  rcases key _ h0 with h | h
  · refine not_isCocartesianEdge_threeProj_zero_two ?_
    have he : e = threeEdge 0 2 (by decide) :=
      Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by
        fin_cases k
        · exact h
        · exact h1
    exact he ▸ hc
  · refine not_isCocartesianEdge_threeProj_one_two ?_
    have he : e = threeEdge 1 2 (by decide) :=
      Canon.Models.GrothPoset.composableArrows_ext _ _ fun k => by
        fin_cases k
        · exact h
        · exact h1
    exact he ▸ hc

/-- The tensor product `max` of a linear order, on its nerve. -/
def maxNerve (α : Type) [LinearOrder α] : nerve α ⊗ nerve α ⟶ nerve α :=
  Canon.Models.OrderNerve.nerveMap₂ max fun _ _ _ _ h h' => max_le_max h h'

/-- The projection `N(0 < 1 < 2) → N(0 < 1)` is strictly monoidal for `max`. -/
theorem threeProj_maxNerve :
    (nerveMap threeProj ⊗ₘ nerveMap threeProj) ≫ maxNerve (Fin 2) =
      maxNerve (Fin 3) ≫ nerveMap threeProj := by
  have key : ∀ a b : Fin 3, max (threeProjFun a) (threeProjFun b) = threeProjFun (max a b) := by
    decide
  ext n p k
  exact congrArg Fin.val (key (p.1.obj k) (p.2.obj k))

end ThreeMax

/-- Non-instance: no `DualityData` exists on `(N(ℕ, ≤), +)`. For `X = 1 + unit` the evaluation
would be an edge `X^∨ + X → unit` of `N(ℕ)`, i.e. `X^∨ + unit + 1 ≤ unit`.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem not_nonempty_dualityData_addNerveNat :
    ¬ Nonempty (DualityData (nerve ℕ) Canon.Models.OrderNerve.addNerveNat) := by
  rintro ⟨E⟩
  let X : (nerve ℕ) _⦋0⦌ := ComposableArrows.mk₀ (E.unit.obj 0 + 1)
  have hs := congrArg (fun y : ComposableArrows ℕ 0 => y.obj 0) (E.ev_src X)
  have ht := congrArg (fun y : ComposableArrows ℕ 0 => y.obj 0) (E.ev_tgt X)
  have hm : (E.ev X).obj 0 ≤ (E.ev X).obj 1 := (E.ev X).monotone (Fin.zero_le 1)
  change (E.ev X).obj 0 = (E.dual X).obj 0 + (E.unit.obj 0 + 1) at hs
  change (E.ev X).obj 1 = E.unit.obj 0 at ht
  omega

/-- The product functor of the category of sets and relations: `X ⊗ Y = X × Y`, and
`(x, y) ~ (x', y')` under `f ⊗ g` iff `x ~ x'` under `f` and `y ~ y'` under `g`. -/
def relProdFunctor : RelCat.{u} × RelCat.{u} ⥤ RelCat.{u} where
  obj p := (p.1 × p.2 : Type u)
  map f := .ofRel {r | (r.1.1, r.2.1) ∈ f.1.rel ∧ (r.1.2, r.2.2) ∈ f.2.rel}
  map_id _ := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    exact Prod.ext_iff.symm
  map_comp _ _ := by
    ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
    constructor
    · rintro ⟨⟨e, he, he'⟩, ⟨f, hf, hf'⟩⟩
      exact ⟨(e, f), ⟨he, hf⟩, ⟨he', hf'⟩⟩
    · rintro ⟨⟨e, f⟩, ⟨he, hf⟩, ⟨he', hf'⟩⟩
      exact ⟨⟨e, he, he'⟩, ⟨f, hf, hf'⟩⟩

/-- The nerve of the product functor, `N(Rel) × N(Rel) → N(Rel)`: a pair of chains of
relations goes to the chain of their products. -/
def relProdNerve : nerve RelCat.{u} ⊗ nerve RelCat.{u} ⟶ nerve RelCat.{u} where
  app _ := TypeCat.ofHom fun p => p.1.prod' p.2 ⋙ relProdFunctor
  naturality _ _ _ := rfl

/-- The point, the one-element set `PUnit`, as an object of the category of sets and
relations. -/
def relPoint : RelCat.{u} := PUnit.{u + 1}

/-- The graph of a map, as a relation. -/
def relGraph (X Y : RelCat.{u}) (f : X → Y) : X ⟶ Y :=
  .ofRel (Function.graph f)

/-- The evaluation `X × X → 1` of a set `X`, relating `(x, x')` to the point iff
`x = x'`. -/
def relEv (X : RelCat.{u}) : relProdFunctor.obj (X, X) ⟶ relPoint.{u} :=
  .ofRel {r | r.1.1 = r.1.2}

/-- The coevaluation `1 → X × X` of a set `X`, relating the point to `(x, x')` iff
`x = x'`. -/
def relCoev (X : RelCat.{u}) : relPoint.{u} ⟶ relProdFunctor.obj (X, X) :=
  .ofRel {r | r.2.1 = r.2.2}

/-- The contraction `(X × Y) × (Y × Z) → X × Z`, relating `((x, y), (y', z))` to
`(x, z)` iff `y = y'`. -/
def relContract (X Y Z : RelCat.{u}) :
    relProdFunctor.obj (relProdFunctor.obj (X, Y), relProdFunctor.obj (Y, Z)) ⟶
      relProdFunctor.obj (X, Z) :=
  .ofRel {r | r.1.1.2 = r.1.2.1 ∧ r.2 = (r.1.1.1, r.1.2.2)}

/-- The isomorphism of sets and relations given by a bijection. -/
def relIso {X Y : Type u} (e : X ≃ Y) : (show RelCat.{u} from X) ≅ (show RelCat.{u} from Y) where
  hom := .ofRel {r | e r.1 = r.2}
  inv := .ofRel {r | e r.2 = r.1}
  hom_inv_id := by
    ext ⟨a, b⟩
    exact ⟨fun ⟨c, h, h'⟩ => e.injective (h.trans h'.symm), fun h => ⟨e a, rfl, congrArg e h.symm⟩⟩
  inv_hom_id := by
    ext ⟨a, b⟩
    exact ⟨fun ⟨c, h, h'⟩ => h.symm.trans h', fun h => ⟨e.symm a, e.apply_symm_apply a,
      (e.apply_symm_apply a).trans h⟩⟩

/-- Products and a point as the monoidal structure of sets and relations. -/
local instance relMonoidalCategoryStruct : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := (X × Y : Type u)
  whiskerLeft X _ _ f := relProdFunctor.map (Prod.mkHom (𝟙 X) f)
  whiskerRight f Y := relProdFunctor.map (Prod.mkHom f (𝟙 Y))
  tensorHom f g := relProdFunctor.map (Prod.mkHom f g)
  tensorUnit := relPoint
  associator X Y Z := relIso (Equiv.prodAssoc X Y Z)
  leftUnitor X := relIso (Equiv.punitProd X)
  rightUnitor X := relIso (Equiv.prodPUnit X)

/-- Composition with a bijection. -/
theorem mem_comp_relIso {X : RelCat.{u}} {Y Z : Type u} (f : X ⟶ (show RelCat.{u} from Y))
    (e : Y ≃ Z) (x : X) (z : Z) :
    (x, z) ∈ (f ≫ (relIso e).hom).rel ↔ (x, e.symm z) ∈ f.rel :=
  ⟨fun ⟨y, hy, h⟩ => (e.eq_symm_apply.2 (show e y = z from h)) ▸ hy,
    fun h => ⟨e.symm z, h, e.apply_symm_apply z⟩⟩

/-- Composition with a bijection. -/
theorem mem_relIso_comp {X Y : Type u} {Z : RelCat.{u}} (e : X ≃ Y)
    (f : (show RelCat.{u} from Y) ⟶ Z) (x : X) (z : Z) :
    (x, z) ∈ ((relIso e).hom ≫ f).rel ↔ (e x, z) ∈ f.rel :=
  ⟨fun ⟨y, h, hy⟩ => (show e x = y from h) ▸ hy, fun h => ⟨e x, rfl, h⟩⟩

/-- Relations with the same pairs are equal. -/
theorem rel_ext {X Y : RelCat.{u}} {f g : X ⟶ Y} (h : ∀ x y, (x, y) ∈ f.rel ↔ (x, y) ∈ g.rel) :
    f = g :=
  RelCat.Hom.ext _ _ (Set.ext fun p => h p.1 p.2)

/-- The category of sets and relations is monoidal. -/
local instance relMonoidalCategory : MonoidalCategory RelCat.{u} where
  tensorHom_def f g := (congrArg relProdFunctor.map (Prod.ext (Category.comp_id _).symm
    (Category.id_comp _).symm)).trans (relProdFunctor.map_comp (Prod.mkHom f (𝟙 _)) (Prod.mkHom (𝟙 _) g))
  id_tensorHom_id X Y := relProdFunctor.map_id (X, Y)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    (relProdFunctor.map_comp (Prod.mkHom f₁ f₂) (Prod.mkHom g₁ g₂)).symm
  whiskerLeft_id X Y := relProdFunctor.map_id (X, Y)
  id_whiskerRight X Y := relProdFunctor.map_id (X, Y)
  associator_naturality f₁ f₂ f₃ := rel_ext fun ⟨⟨a, b⟩, c⟩ ⟨a', b', c'⟩ => by
    refine (mem_comp_relIso _ _ _ _).trans (Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm)
    exact and_assoc
  leftUnitor_naturality f := rel_ext fun ⟨_, a⟩ a' => by
    refine (mem_comp_relIso _ _ _ _).trans (Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm)
    exact and_iff_right rfl
  rightUnitor_naturality f := rel_ext fun ⟨a, _⟩ a' => by
    refine (mem_comp_relIso _ _ _ _).trans (Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm)
    exact and_iff_left rfl
  pentagon W X Y Z := rel_ext fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ⟨a', b', c', d'⟩ => by
    refine Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm
    constructor
    · rintro ⟨⟨⟨a₁, b₁, c₁⟩, d₁⟩, ⟨h₁, h₂⟩, ⟨a₂, ⟨b₂, c₂⟩, d₂⟩, h₃, h₄, h₅⟩
      cases (show (a, b, c) = (a₁, b₁, c₁) from h₁)
      cases (show d = d₁ from h₂)
      cases (show (a, (b, c), d) = (a₂, (b₂, c₂), d₂) from h₃)
      cases (show a = a' from h₄)
      cases (show (b, c, d) = (b', c', d') from h₅)
      rfl
    · intro h
      cases (show (a, b, c, d) = (a', b', c', d') from h)
      exact ⟨⟨⟨a, b, c⟩, d⟩, ⟨rfl, rfl⟩, ⟨a, ⟨b, c⟩, d⟩, rfl, rfl, rfl⟩
  triangle X Y := rel_ext fun ⟨⟨a, b⟩, c⟩ ⟨a', c'⟩ => by
    refine (mem_relIso_comp _ _ _ _).trans ?_
    exact Iff.rfl

/-- The category of sets and relations is symmetric monoidal. -/
local instance relSymmetricCategory : SymmetricCategory RelCat.{u} where
  braiding X Y := relIso (Equiv.prodComm X Y)
  braiding_naturality_right X _ _ f := rel_ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
    refine (mem_comp_relIso _ _ _ _).trans (Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm)
    exact and_comm
  braiding_naturality_left f _ := rel_ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
    refine (mem_comp_relIso _ _ _ _).trans (Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm)
    exact and_comm
  hexagon_forward X Y Z := rel_ext fun ⟨⟨a, b⟩, c⟩ ⟨b', c', a'⟩ => by
    refine (mem_relIso_comp _ _ _ _).trans ((mem_relIso_comp _ _ _ _).trans ?_)
    constructor
    · intro h
      cases (show (b, c, a) = (b', c', a') from h)
      exact ⟨((b, a), c), ⟨rfl, rfl⟩, (b, (a, c)), rfl, rfl, rfl⟩
    · rintro ⟨⟨⟨b₁, a₁⟩, c₁⟩, ⟨h₁, h₂⟩, ⟨b₂, a₂, c₂⟩, h₃, h₄, h₅⟩
      cases (show (b, a) = (b₁, a₁) from h₁)
      cases (show c = c₁ from h₂)
      cases (show (b, a, c) = (b₂, a₂, c₂) from h₃)
      cases (show b = b' from h₄)
      cases (show (c, a) = (c', a') from h₅)
      rfl
  hexagon_reverse X Y Z := rel_ext fun ⟨a, b, c⟩ ⟨⟨c', a'⟩, b'⟩ => by
    constructor
    · rintro ⟨⟨⟨a₁, b₁⟩, c₁⟩, h₁, ⟨c₂, a₂, b₂⟩, h₂, h₃⟩
      cases (show (a₁, b₁, c₁) = (a, b, c) from h₁)
      cases (show (c, (a, b)) = (c₂, a₂, b₂) from h₂)
      cases (show (c', a', b') = (c, a, b) from h₃)
      exact ⟨(a, c, b), ⟨rfl, rfl⟩, ((a, c), b), rfl, rfl, rfl⟩
    · rintro ⟨⟨a₁, c₁, b₁⟩, ⟨h₁, h₂⟩, ⟨⟨a₂, c₂⟩, b₂⟩, h₃, h₄, h₅⟩
      cases (show a = a₁ from h₁)
      cases (show (c, b) = (c₁, b₁) from h₂)
      cases (show (a₂, c₂, b₂) = (a, c, b) from h₃)
      cases (show (c, a) = (c', a') from h₄)
      cases (show b = b' from h₅)
      exact ⟨((a, b), c), rfl, (c, a, b), rfl, rfl⟩
  symmetry X Y := rel_ext fun ⟨a, b⟩ ⟨a', b'⟩ => by
    refine (mem_relIso_comp _ _ _ _).trans ?_
    exact Iff.rfl

/-- Every set is its own dual in the category of sets and relations. -/
local instance relPairing (X : RelCat.{u}) : ExactPairing X X where
  coevaluation' := relCoev X
  evaluation' := relEv X
  coevaluation_evaluation' := rel_ext fun ⟨a, ⟨⟩⟩ ⟨⟨⟩, b⟩ => by
    constructor
    · rintro ⟨⟨a₁, b₁, c₁⟩, ⟨h₁, h₂⟩, ⟨⟨a₂, b₂⟩, c₂⟩, h₃, h₄, h₅⟩
      cases (show a = a₁ from h₁)
      cases (show b₁ = c₁ from h₂)
      cases (show (a₂, b₂, c₂) = (a, b₁, b₁) from h₃)
      cases (show a = b₁ from h₄)
      cases (show a = b from h₅)
      exact ⟨a, rfl, rfl⟩
    · rintro ⟨c, h₁, h₂⟩
      cases (show a = c from h₁)
      cases (show b = a from h₂)
      exact ⟨(a, a, a), ⟨rfl, rfl⟩, ((a, a), a), rfl, rfl, rfl⟩
  evaluation_coevaluation' := rel_ext fun ⟨⟨⟩, a⟩ ⟨b, ⟨⟩⟩ => by
    constructor
    · rintro ⟨⟨⟨a₁, b₁⟩, c₁⟩, ⟨h₁, h₂⟩, ⟨a₂, b₂, c₂⟩, h₃, h₄, h₅⟩
      cases (show a₁ = b₁ from h₁)
      cases (show a = c₁ from h₂)
      cases (show (a₁, a₁, a) = (a₂, b₂, c₂) from h₃)
      cases (show a₁ = b from h₄)
      cases (show b = a from h₅)
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨c, h₁, h₂⟩
      cases (show a = c from h₁)
      cases (show b = a from h₂)
      exact ⟨((a, a), a), ⟨rfl, rfl⟩, (a, a, a), rfl, rfl, rfl⟩

/-- The contraction comes from the evaluation of `Y`: the product is re-bracketed, and the two
factors `Y` are evaluated. -/
theorem relContract_eq_evaluation (X Y Z : RelCat.{u}) :
    relContract X Y Z = (α_ X Y (Y ⊗ Z)).hom ≫
      X ◁ ((α_ Y Y Z).inv ≫ ((β_ Y Y).hom ≫ ε_ Y Y) ▷ Z ≫ (λ_ Z).hom) :=
  rel_ext fun ⟨⟨a, b⟩, b', c⟩ ⟨a', c'⟩ => by
    refine Iff.trans ?_ (mem_relIso_comp _ _ _ _).symm
    constructor
    · rintro ⟨h₁, h₂⟩
      cases (show b = b' from h₁)
      cases (show (a', c') = (a, c) from h₂)
      exact ⟨rfl, ((b, b), c), rfl, (PUnit.unit, c), ⟨⟨(b, b), rfl, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨h₁, ⟨⟨b₁, b₂⟩, c₁⟩, h₂, ⟨⟨⟩, c₂⟩, ⟨⟨⟨b₃, b₄⟩, h₃, h₄⟩, h₅⟩, h₆⟩
      cases (show a = a' from h₁)
      cases (show (b₁, b₂, c₁) = (b, b', c) from h₂)
      cases (show (b', b) = (b₃, b₄) from h₃)
      cases (show b' = b from h₄)
      cases (show c = c₂ from h₅)
      cases (show c = c' from h₆)
      exact ⟨rfl, rfl⟩

/-- Duals in the nerve of the category of sets and relations, with `μ` the nerve of the product:
unit the point, `X^∨ = X`, evaluation `X × X → 1` and coevaluation `1 → X × X` the diagonal
relations, and contraction `(X × Y) × (Y × Z) → X × Z` the relation matching the two
`Y`-factors.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
def dualityDataRel : DualityData (nerve RelCat.{u}) relProdNerve where
  unit := ComposableArrows.mk₀ (C := RelCat.{u}) relPoint
  dual X := X
  ev X := ComposableArrows.mk₁ (relEv (X.obj 0))
  ev_src _ := ComposableArrows.ext₀ rfl
  ev_tgt _ := ComposableArrows.ext₀ rfl
  coev X := ComposableArrows.mk₁ (relCoev (X.obj 0))
  coev_src _ := ComposableArrows.ext₀ rfl
  coev_tgt _ := ComposableArrows.ext₀ rfl
  contract X Y Z := ComposableArrows.mk₁ (relContract (X.obj 0) (Y.obj 0) (Z.obj 0))
  contract_src _ _ _ := ComposableArrows.ext₀ rfl
  contract_tgt _ _ _ := ComposableArrows.ext₀ rfl
  isDuality := isDuality_of_isEquivalence (ofNerve RelCat.{u}) (tensorNerveIso RelCat.{u})
    (Iso.refl _) (fun X => relPairing (nerveEquiv X))
    (fun X => by
      refine (((Category.id_comp _).trans (Category.comp_id _)).trans ?_).symm
      exact (ofNerve_map_hoEdge _).trans (homEquiv_mk₁
        (x := ComposableArrows.mk₀ relPoint) (y := relProdNerve.app _ (X, X)) (relCoev _) _ _))
    (fun X => by
      refine (((Category.id_comp _).trans (Category.comp_id _)).trans ?_).symm
      exact (ofNerve_map_hoEdge _).trans (homEquiv_mk₁
        (x := relProdNerve.app _ (X, X)) (y := ComposableArrows.mk₀ relPoint) (relEv _) _ _))
    (fun X Y Z => by
      refine (Category.comp_id _).trans ?_
      refine (ofNerve_map_hoEdge _).trans ?_
      refine (homEquiv_mk₁
        (x := relProdNerve.app _ (relProdNerve.app _ (X, Y), relProdNerve.app _ (Y, Z)))
        (y := relProdNerve.app _ (X, Z)) (relContract (X.obj 0) (Y.obj 0) (Z.obj 0)) _ _).trans ?_
      refine Eq.trans ?_ (Category.id_comp _).symm
      refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _)).symm
      exact (relContract_eq_evaluation _ _ _).trans (Category.id_comp _).symm)

/-- Identification: the unit is the point, `X^∨ = X`, and the evaluation of `X` is the diagonal
relation `X × X → 1`.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem dualityDataRel_ev (X : (nerve RelCat.{u}) _⦋0⦌) :
    dualityDataRel.unit = ComposableArrows.mk₀ (C := RelCat.{u}) relPoint ∧
      dualityDataRel.dual X = X ∧ dualityDataRel.ev X = ComposableArrows.mk₁ (relEv (X.obj 0)) :=
  ⟨rfl, rfl, rfl⟩

/-- The contraction of `dualityDataRel` is induced by the evaluation, as in the source's item (3):
it is the reassociation `(X × Y) × (Y × Z) → X × ((Y × Y) × Z)`, then `id ⊗ (ev_Y ⊗ id)`, then
the unit law `X × (1 × Z) → X × Z`.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem relContract_eq_ev (X Y Z : RelCat.{u}) :
    relContract X Y Z =
      relGraph _ (relProdFunctor.obj (X, relProdFunctor.obj (relProdFunctor.obj (Y, Y), Z)))
          (fun r : (X × Y) × (Y × Z) => (r.1.1, ((r.1.2, r.2.1), r.2.2))) ≫
        relProdFunctor.map (X := (X, relProdFunctor.obj (relProdFunctor.obj (Y, Y), Z)))
          (Y := (X, relProdFunctor.obj (relPoint, Z)))
          (𝟙 X, relProdFunctor.map (X := (relProdFunctor.obj (Y, Y), Z)) (Y := (relPoint, Z))
            (relEv Y, 𝟙 Z)) ≫
        relGraph (relProdFunctor.obj (X, relProdFunctor.obj (relPoint, Z)))
          (relProdFunctor.obj (X, Z)) (fun r : X × (PUnit × Z) => (r.1, r.2.2)) := by
  ext ⟨⟨⟨x, y⟩, ⟨y', z⟩⟩, ⟨x', z'⟩⟩
  constructor
  · rintro ⟨hy, he⟩
    exact ⟨(x, ((y, y'), z)), rfl, (x, (PUnit.unit, z)), ⟨rfl, hy, rfl⟩, he.symm⟩
  · rintro ⟨_, h₁, ⟨a, ⟨u, c⟩⟩, ⟨ha, hy, hc⟩, h₂⟩
    cases h₁
    cases ha
    cases hc
    cases h₂
    exact ⟨hy, rfl⟩

/-- The snake composite `X ≅ 1 × X → (X × D) × X ≅ X × (D × X) → X × 1 ≅ X` of an
evaluation `D × X → 1` and a coevaluation `1 → X × D`. -/
def relSnake (X D : RelCat.{u}) (ev : relProdFunctor.obj (D, X) ⟶ relPoint.{u})
    (coev : relPoint.{u} ⟶ relProdFunctor.obj (X, D)) : X ⟶ X :=
  relGraph X (relProdFunctor.obj (relPoint, X)) (fun x => (PUnit.unit, x)) ≫
    relProdFunctor.map (X := (relPoint, X)) (Y := (relProdFunctor.obj (X, D), X)) (coev, 𝟙 X) ≫
    relGraph (relProdFunctor.obj (relProdFunctor.obj (X, D), X))
      (relProdFunctor.obj (X, relProdFunctor.obj (D, X)))
      (Equiv.prodAssoc X D X) ≫
    relProdFunctor.map (X := (X, relProdFunctor.obj (D, X))) (Y := (X, relPoint)) (𝟙 X, ev) ≫
    relGraph (relProdFunctor.obj (X, relPoint)) X Prod.fst

/-- `x` is related to `x'` by the snake composite iff some `d` has the point related to
`(x', d)` by the coevaluation and `(d, x)` related to the point by the evaluation. -/
theorem mem_relSnake (X D : RelCat.{u}) (ev : relProdFunctor.obj (D, X) ⟶ relPoint.{u})
    (coev : relPoint.{u} ⟶ relProdFunctor.obj (X, D)) (x x' : X) :
    (x, x') ∈ (relSnake X D ev coev).rel ↔
      ∃ d : D, (PUnit.unit, (x', d)) ∈ coev.rel ∧ ((d, x), PUnit.unit) ∈ ev.rel := by
  simp only [relSnake, RelCat.Hom.rel_comp]
  constructor
  · rintro ⟨⟨_, y⟩, h₁, ⟨⟨a, d⟩, y'⟩, ⟨hc, hy⟩, ⟨a', ⟨d', y''⟩⟩, h₂, ⟨a'', _⟩, ⟨ha, he⟩, h₃⟩
    cases h₁
    cases hy
    cases h₂
    cases ha
    cases h₃
    exact ⟨d, hc, he⟩
  · rintro ⟨d, hc, he⟩
    exact ⟨(PUnit.unit, x), rfl, ((x', d), x), ⟨hc, rfl⟩, (x', (d, x)), rfl,
      (x', PUnit.unit), ⟨rfl, he⟩, rfl⟩

/-- The source's first assertion at the term: `X^∨ = X` is a dual of `X`, i.e. the evaluation
and coevaluation of `dualityDataRel` satisfy the triangle identity
`X ≅ 1 ⊗ X → X ⊗ X^∨ ⊗ X → X ⊗ 1 ≅ X` equal to the identity.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem relSnake_relEv_relCoev (X : RelCat.{u}) : relSnake X X (relEv X) (relCoev X) = 𝟙 X := by
  ext ⟨x, x'⟩
  rw [mem_relSnake]
  constructor
  · rintro ⟨d, hc, he⟩
    exact (show x = d from he.symm).trans (show x' = d from hc).symm
  · rintro (h : x = x')
    exact ⟨x', rfl, h.symm⟩

/-- Separation: at the two-point set `Bool`, the evaluation `Bool × Bool → 1` and the
coevaluation `1 → Bool × Bool` are edges with distinct ends, so the coevaluation cannot serve as
an evaluation (swapping its ends fails). Every evaluation edge of `dualityDataInt` has equal ends
(`dualityDataInt_ev_ends`).
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem dualityDataRel_ev_ends_ne :
    (nerve RelCat.{0}).δ 1 (dualityDataRel.ev (ComposableArrows.mk₀ (Bool : RelCat.{0}))) ≠
      (nerve RelCat.{0}).δ 0 (dualityDataRel.ev (ComposableArrows.mk₀ (Bool : RelCat.{0}))) ∧
    (nerve RelCat.{0}).δ 1 (dualityDataRel.coev (ComposableArrows.mk₀ (Bool : RelCat.{0}))) ≠
      (nerve RelCat.{0}).δ 0 (dualityDataRel.coev (ComposableArrows.mk₀ (Bool : RelCat.{0}))) := by
  have hne : ¬ ((Bool × Bool : Type) = PUnit) := fun h' =>
    absurd ((Equiv.cast h').injective (Subsingleton.elim _ _))
      (show ((true, true) : Bool × Bool) ≠ (false, false) by decide)
  exact ⟨fun h => hne (congrArg (fun v => v.obj 0) h),
    fun h => hne (congrArg (fun v => v.obj 0) h).symm⟩

/-- Non-invertibility: no set `Y` has `Y × Bool` isomorphic to the point in the category of sets
and relations, so `Bool` has no inverse for `μ`, even up to isomorphism.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem isEmpty_iso_prod_bool_punit (Y : RelCat.{0}) :
    IsEmpty (relProdFunctor.obj (Y, (Bool : RelCat.{0})) ≅ relPoint.{0}) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨f, -⟩ := (RelCat.rel_iso_iff i.hom).1 inferInstance
  obtain ⟨y, b⟩ := f.toEquiv.symm.toFun PUnit.unit
  have h : f.toEquiv.toFun (y, b) = f.toEquiv.toFun (y, !b) := rfl
  have hb : b = !b := congrArg Prod.snd (f.toEquiv.injective h)
  cases b <;> cases hb

/-- Competitor: the unit as a dual of `Bool` fails, since no evaluation `1 × Bool → 1` and
coevaluation `1 → Bool × 1` satisfy the triangle identity.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem relSnake_punit_ne
    (ev : relProdFunctor.obj (relPoint.{0}, (Bool : RelCat.{0})) ⟶ relPoint.{0})
    (coev : relPoint.{0} ⟶ relProdFunctor.obj ((Bool : RelCat.{0}), relPoint.{0})) :
    relSnake (Bool : RelCat.{0}) relPoint.{0} ev coev ≠ 𝟙 _ := by
  intro h
  have key : ∀ x x' : Bool, (x, x') ∈ (relSnake (Bool : RelCat.{0}) relPoint.{0} ev coev).rel ↔
      x = x' := fun x x' => by rw [h]; exact Iff.rfl
  obtain ⟨d, hc, -⟩ := (mem_relSnake _ _ _ _ false false).1 ((key false false).2 rfl)
  obtain ⟨d', -, he⟩ := (mem_relSnake _ _ _ _ true true).1 ((key true true).2 rfl)
  have := (key true false).1
    ((mem_relSnake _ _ _ _ true false).2 ⟨d, hc, by cases d; cases d'; exact he⟩)
  exact absurd this (by decide)

end SSet.CocartesianFibrationSanity

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.CocartesianFibration

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

/-- The constant simplicial set `K(S)` (the discrete ∞-groupoid on `S`). -/
abbrev discrete (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv {S : Type u} {m : ℕ} (g : Δ[m] ⟶ discrete S)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_discrete (S : Type u) : KanComplex (discrete S) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv, app_eq_yonedaEquiv] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discrete S) (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv (stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv, Equiv.apply_symm_apply, key]

/-- A constant simplicial set is a quasi-category. -/
local instance (S : Type u) : Quasicategory (discrete S) :=
  have := kanComplex_discrete S
  inferInstance

/-- The discrete ∞-groupoid `K(S)` as an object of `QCat`. -/
abbrev discreteQCat (S : Type u) : QCat.{u} := ⟨discrete S, inferInstance⟩

/-- The functor `M : B → Cat_(∞,1)` constant at the discrete ∞-groupoid `K(S)`, with identity
transports. -/
def constCatValuedFunctor (B : SSet.{u}) (S : Type u) : CatValuedFunctor B where
  obj _ := discreteQCat S
  map _ := 𝟙 _

/-- Witness: the functor `Δ¹ → Cat_(∞,1)` constant at the two-object discrete ∞-groupoid
`K(Bool)`, i.e. the identity functor of `K(Bool)` as an arrow of `Cat_(∞,1)`. -/
def catValuedFunctorBool : CatValuedFunctor (Δ[1] : SSet.{u}) :=
  constCatValuedFunctor Δ[1] (ULift.{u} Bool)

/-- The addition `K(G) × K(G) → K(G)` of an abelian group `G`. -/
def addMap (G : Type u) [AddCommGroup G] : discrete G ⊗ discrete G ⟶ discrete G where
  app _ := TypeCat.ofHom fun p : G × G ↦ p.1 + p.2

/-- The discrete ∞-groupoid `K(ℤ)`. -/
abbrev intSSet : SSet.{u} := discrete (ULift.{u} ℤ)

/-- The symmetric monoidal structure `+` of `K(ℤ)`. -/
abbrev intAdd : intSSet.{u} ⊗ intSSet ⟶ intSSet := addMap _

/-- A simplex of `K(ℤ)` as an integer. -/
abbrev toInt {n : SimplexCategoryᵒᵖ} (X : intSSet.{u}.obj n) : ULift.{u} ℤ := X

/-- Witness: duals in the Picard ∞-groupoid `(K(ℤ), +)`: unit `0`, `X^∨ = -X`, evaluation
`-X + X = 0` and coevaluation `0 = X + -X` the identity edges at `0`, contraction
`(-X + Y) + (-Y + Z) = -X + Z` the identity edge at `-X + Z`. -/
def dualityDataInt : DualityData intSSet.{u} intAdd where
  unit := (0 : ULift.{u} ℤ)
  dual X := -toInt X
  ev _ := (0 : ULift.{u} ℤ)
  ev_src X := by
    change (0 : ULift.{u} ℤ) = -toInt X + toInt X
    exact (neg_add_cancel _).symm
  ev_tgt _ := rfl
  coev _ := (0 : ULift.{u} ℤ)
  coev_src _ := rfl
  coev_tgt X := by
    change (0 : ULift.{u} ℤ) = toInt X + -toInt X
    exact (add_neg_cancel _).symm
  contract X _ Z := -toInt X + toInt Z
  contract_src X Y Z := by
    change -toInt X + toInt Z = (-toInt X + toInt Y) + (-toInt Y + toInt Z)
    abel
  contract_tgt _ _ _ := rfl

/-- Degenerate case: every evaluation edge of `dualityDataInt` has equal ends, since `K(ℤ)` is
constant.
Catalogue: qt-con-the-symmetric-monoidal-2-category-b-m-of-a-lax-symmetric-mon. -/
theorem dualityDataInt_ev_ends (X : intSSet.{u} _⦋0⦌) :
    intSSet.δ 1 (dualityDataInt.ev X) = intSSet.δ 0 (dualityDataInt.ev X) :=
  rfl

end QT.Witnesses.AlgebraicTopology.Quasicategory.CocartesianFibration

namespace AdditionalLemmas.DualityDataSanity

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

variable {M : Type} [CommMonoid M]

/-- In the classifying simplicial set of a commutative monoid, where a morphism is an element,
evaluation and coevaluation are inverse to each other. -/
theorem coev_mul_ev (D : DualityData (BM M) (mulBM M)) (X : (BM M) _⦋0⦌) :
    ((D.coev X).hom : M) * ((D.ev X).hom : M) = 1 := by
  obtain ⟨_, _, t, u, pairing, hcoev, hev, hcontract⟩ := D.isDuality
  have hu : val u.inv * val u.hom = 1 := by rw [← val_comp, u.hom_inv_id, val_id]
  have ht := val_hom_app_mul_val_inv_app t (hoVertex X, hoVertex (D.dual X))
    (hoVertex (D.dual X), hoVertex X)
  have hr : val (ρ_ (hoVertex X)).inv * val (λ_ (hoVertex X)).hom = 1 := by
    rw [← val_rightUnitor t, ← val_comp, Iso.hom_inv_id, val_id]
  have hz := congrArg val (pairing X).evaluation_coevaluation'
  rw [val_comp, val_comp, val_comp, val_whiskerLeft t, val_whiskerRight t, val_associator t,
    mul_one, hr] at hz
  have hc := (congrArg val (hcoev X)).trans ((val_comp _ _).trans
    (congrArg (· * val u.inv) ((val_comp _ _).trans (congrArg (_ * ·) (val_hoEdge _)))))
  have he := (congrArg val (hev X)).trans ((val_comp _ _).trans
    (congrArg (· * _) ((val_comp _ _).trans (congrArg (val u.hom * ·) (val_hoEdge _)))))
  have hz' := (congrArg₂ (fun a b : M => a * b) he hc).symm.trans hz
  have key (a b c d p q : M) (hab : a * b = 1) (hcd : c * d = 1) :
      q * p = b * p * d * (c * q * a) :=
    calc q * p = q * p * (a * b) * (c * d) := by rw [hab, hcd, mul_one, mul_one]
      _ = _ := by simp only [mul_comm, mul_left_comm]
  exact (key _ _ _ _ _ _ hu ht).trans hz'

/-- There the contractions are invertible. -/
theorem isUnit_contract (D : DualityData (BM M) (mulBM M)) (X Y Z : (BM M) _⦋0⦌) :
    IsUnit ((D.contract X Y Z).hom : M) := by
  obtain ⟨_, _, t, u, pairing, hcoev, hev, hcontract⟩ := D.isDuality
  have ht (p : hoFunctor.obj (BM M) × hoFunctor.obj (BM M)) : IsUnit (val (t.hom.app p)) :=
    isUnit_val (t.app p)
  have hz := congrArg val (pairing Y).evaluation_coevaluation'
  rw [val_comp, val_comp, val_comp, val_whiskerLeft t, val_whiskerRight t, val_associator t,
    mul_one] at hz
  have he : IsUnit (val (pairing Y).evaluation') :=
    isUnit_of_mul_isUnit_left (hz ▸ (isUnit_val (ρ_ (hoVertex Y)).symm).mul (isUnit_val (λ_ _)))
  have hr := isUnit_val_comp (ht (hoVertex ((mulBM M).app _ (D.dual X, Y)),
      hoVertex ((mulBM M).app _ (D.dual Y, Z))))
    (isUnit_val_comp ((val_tensorHom t (t.hom.app (hoVertex (D.dual X), hoVertex Y))
        (t.hom.app (hoVertex (D.dual Y), hoVertex Z))).symm ▸ (ht _).mul (ht _))
      (isUnit_val_comp (isUnit_val (α_ (hoVertex (D.dual X)) (hoVertex Y)
        (hoVertex (D.dual Y) ⊗ hoVertex Z))) ((val_whiskerLeft t (hoVertex (D.dual X)) _).symm ▸
          isUnit_val_comp (isUnit_val (α_ _ _ _).symm) (isUnit_val_comp
            ((val_whiskerRight t _ (hoVertex Z)).symm ▸ isUnit_val_comp (isUnit_val (β_ _ _)) he)
            (isUnit_val (λ_ _))))))
  have hc := (congrArg val (hcontract X Y Z)).symm ▸ hr
  rw [show val (hoEdge (.mk (D.contract X Y Z) (D.contract_src X Y Z) (D.contract_tgt X Y Z)) ≫
      t.hom.app (hoVertex (D.dual X), hoVertex Z)) =
        val (t.hom.app (hoVertex (D.dual X), hoVertex Z)) * ((D.contract X Y Z).hom : M) from
    (val_comp _ _).trans (congrArg (fun m : M => _ * m) (val_hoEdge _))] at hc
  exact isUnit_of_mul_isUnit_right hc

/-- The unit of the duals is a unit of the product, up to isomorphism. -/
theorem nonempty_iso_unit {B : SSet.{u}} {μ : B ⊗ B ⟶ B} (D : DualityData B μ) (X : B _⦋0⦌) :
    Nonempty (hoVertex (μ.app _ (D.unit, X)) ≅ hoVertex X) := by
  obtain ⟨_, _, t, i, _⟩ := D.isDuality
  exact ⟨t.app (hoVertex D.unit, hoVertex X) ≪≫ whiskerRightIso i _ ≪≫ λ_ _⟩

/-- The first projection has no duals in the nerve of `0 < 1`, since it has no unit. -/
theorem isEmpty_dualityData_fst : IsEmpty (DualityData (nerve (Fin 2)) (fst _ _)) := by
  refine ⟨fun D => ?_⟩
  have h (i : Fin 2) : nerveEquiv D.unit = i :=
    ((ofNerve (Fin 2)).mapIso (nonempty_iso_unit D (nerveEquiv.symm i)).some).to_eq
  exact absurd ((h 0).symm.trans (h 1)) (by decide)

end AdditionalLemmas.DualityDataSanity
