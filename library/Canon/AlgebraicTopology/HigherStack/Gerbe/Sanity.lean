import Canon.AlgebraicTopology.HigherStack.Gerbe
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples

universe u

open CategoryTheory Limits Opposite Simplicial Topology TopologicalSpace AlgebraicTopology.DoldKan
  MonoidalCategory CartesianMonoidalCategory

namespace HigherStack.Gerbe

section Helpers

/-- A homotopy `f ≃ g` precomposed with `e` is a homotopy `e ≫ f ≃ e ≫ g`. -/
private noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy (e ≫ f) (e ≫ g) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm e)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
private theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K => Nonempty (SSet.Homotopy a b)) a b →
          Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b))
            (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- Homotopy classes are stable under precomposition. -/
private theorem eqvGen_precomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {a b : X ⟶ Y}
    (h : Relation.EqvGen (fun a b : X ⟶ Y => Nonempty (SSet.Homotopy a b)) a b) :
    Relation.EqvGen (fun a b : X' ⟶ Y => Nonempty (SSet.Homotopy a b)) (e ≫ a) (e ≫ b) := by
  induction h with
  | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp e hab.some⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- An isomorphism followed by a weak equivalence is a weak equivalence. -/
private theorem isWeakEquivalence_iso_comp {A B Y : SSet.{u}} (e : A ⟶ B) [IsIso e] {w : B ⟶ Y}
    (hw : SSet.IsWeakEquivalence w) : SSet.IsWeakEquivalence (e ≫ w) := by
  intro K _
  obtain ⟨h₁, h₂⟩ := hw K
  refine ⟨fun g => ?_, fun h h' hh => h₂ h h' ?_⟩
  · obtain ⟨h, hh⟩ := h₁ (inv e ≫ g)
    refine ⟨h, ?_⟩
    simpa only [Category.assoc, IsIso.hom_inv_id_assoc] using eqvGen_precomp e hh
  · simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using eqvGen_precomp (inv e) hh

/-- `Splitting.IndexSet ⦋0⦌` has exactly one element, the identity. -/
private instance : Unique (SimplicialObject.Splitting.IndexSet (op ⦋0⦌)) where
  default := SimplicialObject.Splitting.IndexSet.id _
  uniq A := (SimplicialObject.Splitting.IndexSet.eqId_iff_len_le A).2 (Nat.zero_le _)

/-- The vertices of `Γ₀(A[n])` are the degree-`0` term of `A[n]`. -/
private noncomputable def emVertexIso (A : AddCommGrpCat.{u}) (n : ℕ) :
    (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj A)).obj
        (op ⦋0⦌) ≅
      ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj A).X 0 :=
  coproductUniqueIso _

/-- The zero vertex of `K(A, n)`. -/
private noncomputable def emZero (A : AddCommGrpCat.{u}) (n : ℕ) :
    (SSet.eilenbergMacLane A n) _⦋0⦌ :=
  (0 : (Γ₀.obj
    ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj A)).obj
      (op ⦋0⦌))

/-- `Δ[0]` is a Kan complex: every horn has a filler, since `Δ[0]` is terminal. -/
private theorem kanComplex_stdSimplex_zero : SSet.KanComplex (Δ[0] : SSet.{u}) :=
  SSet.KanComplex.iff.2 fun _ _ _ _ => ⟨SSet.stdSimplex.isTerminalObj₀.from _,
    fun _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- The realisation of `Δ[0]` is a point. -/
private theorem subsingleton_toTop_stdSimplex_zero :
    Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
  (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋0⦌)).injective.subsingleton

/-- Generalised loops in a subsingleton space are all equal. -/
private theorem subsingleton_pi_of_subsingleton {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    (i : ℕ) (y : Y) : Subsingleton (π_ i Y y) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [GenLoop.ext p q fun _ => Subsingleton.elim _ _]⟩

/-- A map of simplicial sets whose source and target have exactly one simplex in each degree is
an isomorphism. -/
private theorem isIso_of_subsingleton {A B : SSet.{u}} (f : A ⟶ B)
    (hA : ∀ m, Subsingleton (A.obj m)) (hA' : ∀ m, Nonempty (A.obj m))
    (hB : ∀ m, Subsingleton (B.obj m)) : IsIso f := by
  have : ∀ m, IsIso (f.app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun _ _ _ => (hA m).elim _ _, fun b => ⟨(hA' m).some, (hB m).elim _ _⟩⟩
  exact NatIso.isIso_of_isIso_app f

/-- The unique map `Δ ⟶ ⦋0⦌` of the simplex category. -/
private noncomputable abbrev toZero (Δ : SimplexCategory) : Δ ⟶ ⦋0⦌ :=
  SimplexCategory.isTerminalZero.from Δ

/-- The simplicial abelian group `Γ₀(A[0])`. -/
private noncomputable abbrev emZeroGroup (A : AddCommGrpCat.{u}) :
    SimplicialObject AddCommGrpCat.{u} :=
  Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj A)

private theorem emZeroGroup_map_comp_map (A : AddCommGrpCat.{u}) (Δ : SimplexCategory) :
    (emZeroGroup A).map (toZero Δ).op ≫
      (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ 0).op = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext
    (SimplexCategory.const ⦋0⦌ Δ 0 ≫ toZero Δ) (𝟙 _), op_id, CategoryTheory.Functor.map_id]

private theorem emZeroGroup_map_comp_map' (A : AddCommGrpCat.{u}) (Δ : SimplexCategory) :
    (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ 0).op ≫
      (emZeroGroup A).map (toZero Δ).op = 𝟙 _ := by
  apply (Γ₀.splitting _).hom_ext'
  rintro ⟨⟨⟨k⟩⟩, e, he⟩
  rcases k with _ | k
  · have : Epi e := he
    have h := Γ₀.Obj.map_epi_on_summand_id
      ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj A) e
    refine (?_ : _ = _).trans (Category.comp_id _).symm
    change ((Γ₀.splitting _).cofan _).inj (SimplicialObject.Splitting.IndexSet.mk e) ≫ _ =
      ((Γ₀.splitting _).cofan _).inj (SimplicialObject.Splitting.IndexSet.mk e)
    rw [← h]
    simp only [← Functor.map_comp, ← op_comp]
    have key : e.op ≫ (toZero Δ ≫ SimplexCategory.const ⦋0⦌ Δ 0).op = e.op := by
      rw [← op_comp, SimplexCategory.isTerminalZero.hom_ext
        ((toZero Δ ≫ SimplexCategory.const ⦋0⦌ Δ 0) ≫ e) e]
    erw [Category.assoc, ← Functor.map_comp, key]
    rfl
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0 A (k + 1)
      (by omega)).eq_of_src _ _

/-- `Γ₀(A[0])` is the constant simplicial object on its vertices. -/
private noncomputable def emZeroGroupIso (A : AddCommGrpCat.{u}) :
    (SimplicialObject.const AddCommGrpCat.{u}).obj ((emZeroGroup A).obj (op ⦋0⦌)) ≅
      emZeroGroup A :=
  NatIso.ofComponents
    (fun Δ => ⟨(emZeroGroup A).map (toZero Δ.unop).op,
      (emZeroGroup A).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op,
      emZeroGroup_map_comp_map A Δ.unop, emZeroGroup_map_comp_map' A Δ.unop⟩)
    (fun {Δ Δ'} θ => by
      change 𝟙 _ ≫ (emZeroGroup A).map (toZero Δ'.unop).op = _
      rw [Category.id_comp, ← Functor.map_comp]
      congr 1)

/-- `K(A, 0)` is the constant simplicial set on its vertices. -/
private noncomputable def emZeroIso (A : AddCommGrpCat.{u}) :
    SSet.eilenbergMacLane A 0 ≅
      (Functor.const SimplexCategoryᵒᵖ).obj ((SSet.eilenbergMacLane A 0) _⦋0⦌) :=
  Functor.isoWhiskerRight (emZeroGroupIso A).symm (forget AddCommGrpCat.{u}) ≪≫
    Functor.constComp _ _ _

/-- A map from a standard simplex to a constant simplicial set is constant. -/
private theorem app_eq_yonedaEquiv_const {S : Type u} {m : ℕ}
    (g : Δ[m] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S) (k : SimplexCategoryᵒᵖ)
    (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
private theorem kanComplex_const (S : Type u) :
    SSet.KanComplex ((Functor.const SimplexCategoryᵒᵖ).obj S) := by
  rw [SSet.KanComplex.iff]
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
        rwa [app_eq_yonedaEquiv_const, app_eq_yonedaEquiv_const] at h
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
  refine ⟨(SSet.yonedaEquiv (X := (Functor.const _).obj S) (n := ⦋n + 1⦌)).symm x,
    fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv_const (SSet.stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv_const, Equiv.apply_symm_apply, key]

/-- `Δ[0]` has exactly one simplex in each degree. -/
private theorem subsingleton_stdSimplex_zero (m : SimplexCategoryᵒᵖ) :
    Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The two ends of a homotopy into a constant simplicial set agree on vertices. -/
private theorem homotopy_app_zero_const {Z : SSet.{u}} {S : Type u}
    {p q : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S} (H : SSet.Homotopy p q)
    (z : Z _⦋0⦌) : p.app _ z = q.app _ z := by
  let yz : Δ[0] ⟶ Z := SSet.yonedaEquiv.symm z
  let L : Δ[1] ⟶ Z ⊗ Δ[1] := lift (SSet.stdSimplex.isTerminalObj₀.from _ ≫ yz) (𝟙 _)
  have hL (i : Fin 2) : yz ≫ lift (𝟙 Z) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ L := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, Category.comp_id, L]
      rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (SSet.const _ ≫ SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
    · simp only [Category.assoc, lift_snd, Category.comp_id, L, SSet.comp_const]
  have hv (i : Fin 2) :
      (lift (𝟙 Z) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.h).app _ z =
        SSet.yonedaEquiv (L ≫ H.h) := by
    have := SSet.yonedaEquiv_comp yz
      (lift (𝟙 Z) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H.h)
    rw [Equiv.apply_symm_apply] at this
    rw [← this, ← Category.assoc, hL i, Category.assoc, SSet.yonedaEquiv_comp,
      app_eq_yonedaEquiv_const]
  have e₀ : p.app _ z = (SSet.ι₀ ≫ H.h).app _ z := by rw [H.h₀]
  have e₁ : q.app _ z = (SSet.ι₁ ≫ H.h).app _ z := by rw [H.h₁]
  exact e₀.trans ((hv 0).trans ((hv 1).symm.trans e₁.symm))

/-- Maps into a constant simplicial set in the same homotopy class agree on vertices. -/
private theorem eqvGen_app_zero_const {Z : SSet.{u}} {S : Type u}
    {p q : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S}
    (h : Relation.EqvGen (fun a b : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S =>
      Nonempty (SSet.Homotopy a b)) p q) (z : Z _⦋0⦌) : p.app _ z = q.app _ z := by
  induction h with
  | rel a b hab => exact homotopy_app_zero_const hab.some z
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Helpers

section Torsor

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-- The trivial `G`-torsor is `G` acting on itself by left translation. Its sections over
every `U` are `G(U)`, with the action `g • s = g * s`.
Catalogue: ht-def-g-torsor. -/
theorem torsor_exists_translation (G : Sheaf J GrpCat.{u}) (U : Cᵒᵖ) :
    ∃ e : (Sheaf.Torsor.trivial G).sheaf.obj.obj U ≃ G.obj.obj U,
      ∀ (g : G.obj.obj U) (s : (Sheaf.Torsor.trivial G).sheaf.obj.obj U),
        e ((Sheaf.Torsor.trivial G).smul U g s) = g * e s :=
  ⟨Equiv.refl (G.obj.obj U), fun _ _ => rfl⟩

/-- A torsor isomorphic to the trivial torsor has a section over every object (the image of
`1`); in particular a trivial torsor has a global section when `C` has a terminal object.
Catalogue: ht-def-g-torsor. -/
theorem torsor_nonempty_of_iso_trivial {G : Sheaf J GrpCat.{u}} {P : Sheaf.Torsor G}
    (e : P ≅ Sheaf.Torsor.trivial G) (U : Cᵒᵖ) : Nonempty (P.sheaf.obj.obj U) :=
  ⟨(e.inv : Sheaf.Torsor.Hom _ _).hom.hom.app U (1 : G.obj.obj U)⟩

/-- The action on a torsor is free: an element fixing a section is the identity. In particular a
nontrivial `G` acting trivially on a sheaf with a section is not a torsor.
Catalogue: ht-def-g-torsor. -/
theorem torsor_eq_one_of_smul_eq_self {G : Sheaf J GrpCat.{u}} (P : Sheaf.Torsor G) {U : Cᵒᵖ}
    {g : G.obj.obj U} {s : P.sheaf.obj.obj U} (h : P.smul U g s = s) : g = 1 :=
  (P.existsUnique_smul_eq U s s).unique h (P.one_smul U s)

/-- For the trivial topology, where only maximal sieves cover, every torsor has a section over
every object. The empty sheaf with its vacuous action is therefore not a torsor.
Catalogue: ht-def-g-torsor. -/
theorem torsor_nonempty_of_bot {G : Sheaf (⊥ : GrothendieckTopology C) GrpCat.{u}}
    (P : Sheaf.Torsor G) (U : C) : Nonempty (P.sheaf.obj.obj (op U)) := by
  obtain ⟨S, hS, h⟩ := P.locallyNonempty U
  rw [GrothendieckTopology.bot_covering] at hS
  subst hS
  exact h (𝟙 U) trivial

end Torsor

/-- `EG = ℝ → BG = ℝ/ℤ` for `G = ℤ` (as `zmultiples 1`) is a `G`-torsor, and `EG`
is contractible.
Catalogue: ht-def-g-torsor-2. -/
theorem real_isTorsor_addCircle :
    IsAddQuotientCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ))
        (AddSubgroup.zmultiples (1 : ℝ)) ∧
      ContractibleSpace ℝ :=
  ⟨AddCircle.isAddQuotientCoveringMap_coe 1, inferInstance⟩

/-- A topological `G`-torsor `X̃ → X` is a covering map; in particular the projection is a local
homeomorphism, which the sheaf-theoretic reading of torsors uses.
Catalogue: ht-def-g-torsor-2. -/
theorem isCoveringMap_of_isQuotientCoveringMap {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [Group G] [MulAction G E] {f : E → X}
    (hf : IsQuotientCoveringMap f G) : IsCoveringMap f :=
  hf.isCoveringMap

/-- The rationals inside the reals, as an additive subgroup.
Catalogue: ht-def-g-torsor-2. -/
noncomputable abbrev ratSubgroup : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range

/-- Excluded case: the free translation action of `ℚ` on `ℝ` is not a covering-space action, so
`ℝ → ℝ/ℚ` is not a `ℚ`-torsor for any map `f`, even though the action is free with the right
quotient. Freeness with `X̃/G ≃ X` is therefore not enough.
Catalogue: ht-def-g-torsor-2. -/
theorem not_isAddQuotientCoveringMap_rat {Y : Type*} [TopologicalSpace Y] (f : ℝ → Y) :
    ¬ IsAddQuotientCoveringMap f ratSubgroup := by
  intro hf
  obtain ⟨U, hU, h⟩ := hf.disjoint 0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hqU : (q : ℝ) ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hq0]; exact hqε)
  have h0U : (0 : ℝ) ∈ U := mem_of_mem_nhds hU
  have := h ⟨q, q, rfl⟩ ⟨q, ⟨0, h0U, by
    simp only [AddSubgroup.vadd_def, vadd_eq_add, add_zero]⟩, hqU⟩
  have hq : (q : ℝ) = 0 := congrArg Subtype.val this
  exact (ne_of_gt hq0) hq

/-- `H^0_sheaf(X; G) ≅ G(X)`, the global sections, for an abelian sheaf `G` on `X`.
Catalogue: ht-def-sheaf-cohomology. -/
theorem sheafH_zero_equiv_globalSections {X : TopCat.{u}}
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] :
    Nonempty (Sheaf.H G 0 ≃+ G.obj.obj (op ⊤)) :=
  ⟨Sheaf.H.equiv₀ G isTerminalTop⟩

/-- Degenerate case: over the empty space `H^0_sheaf(X; G)` is trivial, since `⊤ = ⊥` and the
sections of a sheaf over `⊥` form a terminal, hence zero, group.
Catalogue: ht-def-sheaf-cohomology. -/
theorem sheafH_zero_subsingleton_of_isEmpty {X : TopCat.{u}} [IsEmpty X]
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] :
    Subsingleton (Sheaf.H G 0) := by
  have h : (⊤ : Opens X) = ⊥ := Subsingleton.elim _ _
  have := AddCommGrpCat.subsingleton_of_isZero
    (IsZero.of_iso (isZero_zero _) ((TopCat.Sheaf.isTerminalOfEqEmpty G h).uniqueUpToIso
      HasZeroObject.zeroIsTerminal))
  exact (Sheaf.H.equiv₀ G isTerminalTop).toEquiv.subsingleton

section NGerbe

variable {X : TopCat.{u}}

/-- The constant simplicial presheaf `U ↦ Δ[0]`. -/
private abbrev pointPresheaf (X : TopCat.{u}) : SimplicialPresheaf (Opens X) :=
  (Functor.const (Opens X)ᵒᵖ).obj Δ[0]

/-- The action of `K(G, n)` on any `F` by the projection, `a • s = s`. -/
private noncomputable def projAction (G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ)
    (F : SimplicialPresheaf (Opens X)) : SimplicialPresheaf.EilenbergMacLaneAction G n F where
  act := snd _ _
  zero_act _ _ _ := rfl
  add_act _ _ _ _ _ := rfl

/-- Over the empty space the point presheaf is an `n`-stack: its values are points, and so are
its mapping spaces. -/
private theorem isNStack_pointPresheaf [IsEmpty X] (n : ℕ∞) :
    SimplicialPresheaf.IsNStack n (Opens.grothendieckTopology X) (pointPresheaf X) := by
  have hsub : ∀ P : SimplicialPresheaf (Opens X), Subsingleton (P ⟶ pointPresheaf X) :=
    fun _ => ⟨fun _ _ =>
      NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hne : ∀ P : SimplicialPresheaf (Opens X), Nonempty (P ⟶ pointPresheaf X) :=
    fun _ => ⟨{ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
                naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩
  refine ⟨⟨fun _ => kanComplex_stdSimplex_zero, fun U S _ => ?_⟩, fun U i _ x =>
    @subsingleton_pi_of_subsingleton _ _ subsingleton_toTop_stdSimplex_zero i x⟩
  have := isIso_of_subsingleton
    (SimplicialPresheaf.mapSpacePre
      (SimplicialPresheaf.hocolimReplacement.map S.functorInclusion) (pointPresheaf X))
    (fun _ => hsub _) (fun _ => hne _) (fun _ => hsub _)
  exact isWeakEquivalence_of_isIso _

/-- Admission: over the empty space the point presheaf is an `n`-gerbe for every band `G`.
Catalogue: ht-def-n-gerbe. -/
theorem isNGerbe_pointPresheaf [IsEmpty X] (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    SimplicialPresheaf.IsNGerbe n G (pointPresheaf X) :=
  ⟨isNStack_pointPresheaf n, ⟨projAction _ n _, fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x⟩

/-- Admission: over the empty space the point presheaf is a gerbe banded by `G`.
Catalogue: ht-def-gerbe-2. -/
theorem isGerbe_pointPresheaf [IsEmpty X] (G : Type u) [CommGroup G] :
    SimplicialPresheaf.IsGerbe G (pointPresheaf X) :=
  isNGerbe_pointPresheaf 1 _

/-- Remark (holds by definition, `Iff.rfl`; not a sanity check): for an abelian group `G`, a
`1`-gerbe banded by the constant sheaf `G` is the same as a gerbe banded by `G`.
Catalogue: ht-def-n-gerbe, ht-def-gerbe-2. -/
theorem isNGerbe_one_constantSheaf_iff_isGerbe (G : Type u) [CommGroup G]
    (F : SimplicialPresheaf (Opens X)) :
    SimplicialPresheaf.IsNGerbe 1
        ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (Additive G))) F ↔
      SimplicialPresheaf.IsGerbe G F :=
  Iff.rfl

/-- On the empty space the stalk clauses are vacuous: `n`-gerbes are exactly the `n`-stacks.
Catalogue: ht-def-n-gerbe. -/
theorem isNGerbe_iff_of_isEmpty [IsEmpty X] (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (F : SimplicialPresheaf (Opens X)) :
    SimplicialPresheaf.IsNGerbe n G F ↔
      SimplicialPresheaf.IsNStack n (Opens.grothendieckTopology X) F :=
  ⟨fun h => h.1, fun h =>
    ⟨h, ⟨projAction _ n F, fun x => isEmptyElim x⟩, fun x => isEmptyElim x⟩⟩

/-- On the empty space the stalk clauses are vacuous: gerbes are exactly the `1`-stacks.
Catalogue: ht-def-gerbe-2. -/
theorem isGerbe_iff_of_isEmpty [IsEmpty X] (G : Type u) [CommGroup G]
    (F : SimplicialPresheaf (Opens X)) :
    SimplicialPresheaf.IsGerbe G F ↔
      SimplicialPresheaf.IsNStack 1 (Opens.grothendieckTopology X) F :=
  isNGerbe_iff_of_isEmpty 1 _ F

/-- An `n`-gerbe is locally nonempty: a stack with a stalk that has no vertex is not an
`n`-gerbe.
Catalogue: ht-def-n-gerbe. -/
theorem not_isNGerbe_of_isEmpty_stalk (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (F : SimplicialPresheaf (Opens X)) (x : X)
    (hx : IsEmpty ((TopCat.Presheaf.stalk F x) _⦋0⦌)) :
    ¬ SimplicialPresheaf.IsNGerbe n G F := by
  rintro ⟨-, -, h⟩
  exact hx.false (h x).1.some

/-- A gerbe is locally nonempty: a stack with a stalk that has no vertex is not a gerbe.
Catalogue: ht-def-gerbe-2. -/
theorem not_isGerbe_of_isEmpty_stalk (G : Type u) [CommGroup G]
    (F : SimplicialPresheaf (Opens X)) (x : X)
    (hx : IsEmpty ((TopCat.Presheaf.stalk F x) _⦋0⦌)) : ¬ SimplicialPresheaf.IsGerbe G F :=
  not_isNGerbe_of_isEmpty_stalk 1 _ F x hx

/-- Remark (unfolds the definition). The band is global and uses the
restriction maps of `G`: an `n`-gerbe carries an action of
`K(G, n) = (U ↦ K(G(U), n))` whose shear map is a weak equivalence on every stalk, and which
commutes with restriction along `G`'s restriction maps. A stalk-only definition fails this. On
`S¹`, with `L` the sign-twisted `ℤ/3` local system, the constant sheaf `ℤ/3` (discrete) has
every stalk `≃ K(L_x, 0)`, but it carries no such action of `L`: an `L`-torsor on `S¹` is
trivial (`H¹(S¹; L) = 0`), so its global sections are `L(S¹) = 0`, one point, not three.
Catalogue: ht-def-n-gerbe, ht-def-gerbe-2. -/
theorem IsNGerbe.exists_band {n : ℕ} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    {F : SimplicialPresheaf (Opens X)} (h : SimplicialPresheaf.IsNGerbe n G F) :
    ∃ a : SimplicialPresheaf.EilenbergMacLaneAction G.presheaf n F,
      (∀ x : X,
        SSet.IsWeakEquivalence ((TopCat.Presheaf.stalkFunctor SSet.{u} x).map a.shear)) ∧
      ∀ {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) (m : SimplexCategoryᵒᵖ)
        (g : ((SimplicialPresheaf.eilenbergMacLane G.presheaf n).obj U).obj m)
        (s : (F.obj U).obj m),
        (F.map f).app m ((a.act.app U).app m (g, s)) =
          (a.act.app V).app m
            (((SimplicialPresheaf.eilenbergMacLane G.presheaf n).map f).app m g,
              (F.map f).app m s) := by
  obtain ⟨a, ha⟩ := h.2.1
  refine ⟨a, ha, fun {U V} f m g s => ?_⟩
  have h := NatTrans.congr_app (a.act.naturality f) m
  exact (congrArg
    (fun φ : ((SimplicialPresheaf.eilenbergMacLane G.presheaf n ⊗ F).obj U).obj m ⟶
      (F.obj V).obj m => φ (g, s)) h).symm

/-- Remark (unfolds the definition). `n = 0` and `G`-torsors: the band of a
`0`-gerbe makes the vertex group
`K(G(U), 0)_0 ≃ G(U)` act on the vertices `F(U)_0`, unitally, additively and naturally along
`G`'s restriction maps. These are the fields `one_smul`, `mul_smul` and `map_smul` of
`Sheaf.Torsor`, written additively.
Catalogue: ht-def-n-gerbe, ht-def-g-torsor. -/
theorem IsNGerbe.zero_exists_vertexAction {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    {F : SimplicialPresheaf (Opens X)} (h : SimplicialPresheaf.IsNGerbe 0 G F) :
    ∃ smul : ∀ U : (Opens X)ᵒᵖ,
        (Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) 0).obj
          (G.presheaf.obj U))).obj (op ⦋0⦌) → (F.obj U) _⦋0⦌ → (F.obj U) _⦋0⦌,
      (∀ U s, smul U 0 s = s) ∧ (∀ U g g' s, smul U (g + g') s = smul U g (smul U g' s)) ∧
      ∀ {U V : (Opens X)ᵒᵖ} (f : U ⟶ V) g s, (F.map f).app _ (smul U g s) =
        smul V (((SimplicialPresheaf.eilenbergMacLane G.presheaf 0).map f).app _ g)
          ((F.map f).app _ s) := by
  obtain ⟨a, -, hnat⟩ := IsNGerbe.exists_band h
  exact ⟨fun U g s => (a.act.app U).app _ (g, s), fun U s => a.zero_act U _ s,
    fun U g g' s => a.add_act U _ g g' s, fun f g s => hnat f _ g s⟩

/-- The vertices of `K(A, 0)` are the elements of `A`: `K(A, 0)` is `A` as a discrete space.
Catalogue: ht-def-n-gerbe. -/
theorem eilenbergMacLane_zero_vertices (A : AddCommGrpCat.{u}) :
    Nonempty ((SSet.eilenbergMacLane A 0) _⦋0⦌ ≃ A) :=
  ⟨((forget AddCommGrpCat.{u}).mapIso (emVertexIso A 0 ≪≫
    HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 A)).toEquiv⟩

/-- `K(A, n + 1)` has a single vertex: it is connected and reduced.
Catalogue: ht-def-n-gerbe. -/
theorem subsingleton_eilenbergMacLane_vertices (A : AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton ((SSet.eilenbergMacLane A (n + 1)) _⦋0⦌) :=
  AddCommGrpCat.subsingleton_of_isZero
    ((HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) (n + 1) A 0
      (by omega)).of_iso (emVertexIso A (n + 1)))

/-- When `⊤` is the only neighbourhood of `x`, `⊤` is terminal in `(OpenNhds x)ᵒᵖ`. -/
private noncomputable def isTerminalTopOpenNhds (x : X) (hx : ∀ U : Opens X, x ∈ U → U = ⊤) :
    IsTerminal (op (⊤ : OpenNhds x)) :=
  (IsInitial.ofUniqueHom (fun U => homOfLE (by
      rw [OpenNhds.le_def, hx U.1 U.2]; exact le_rfl))
    (fun _ _ => Subsingleton.elim _ _)).op

/-- When `⊤` is the only neighbourhood of `x`, the germ at `⊤` is an isomorphism. -/
private theorem isIso_germ_top (P : SimplicialPresheaf (Opens X)) (x : X)
    (hx : ∀ U : Opens X, x ∈ U → U = ⊤) :
    IsIso (TopCat.Presheaf.germ (C := SSet.{u}) (X := X) P ⊤ x trivial) :=
  isIso_ι_of_isTerminal (isTerminalTopOpenNhds x hx) _

/-- Exclusion, testing the shear clause. When `⊤` is the only open neighbourhood of `x` (the
one-point space, or the closed point of the Sierpiński space) and `G(⊤)` is nontrivial, the
point presheaf `U ↦ Δ[0]` is not a `0`-gerbe banded by `G`. The stalk of `K(G, 0) × Δ[0]` at `x`
is `K(G(⊤), 0)`, the constant simplicial set on `G(⊤)`, while the stalk of `Δ[0] × Δ[0]` is a
point; a map to the Kan complex `const Bool` separating two vertices is not homotopic to one
through a point, since homotopies into a constant simplicial set fix vertex values. Without the
shear clause the projection action would make the point presheaf a `0`-gerbe.
Catalogue: ht-def-n-gerbe. -/
theorem not_isNGerbe_zero_point_top (G : TopCat.Sheaf AddCommGrpCat.{u} X) (x : X)
    (hx : ∀ U : Opens X, x ∈ U → U = ⊤)
    (hG : Nontrivial ((G.presheaf.obj (op ⊤) : AddCommGrpCat.{u}) : Type u)) :
    ¬ SimplicialPresheaf.IsNGerbe 0 G ((Functor.const (Opens X)ᵒᵖ).obj Δ[0]) := by
  classical
  rintro ⟨-, ⟨a, ha⟩, -⟩
  let F : SimplicialPresheaf (Opens X) := (Functor.const (Opens X)ᵒᵖ).obj Δ[0]
  let A : AddCommGrpCat.{u} := G.presheaf.obj (op ⊤)
  let E : SimplicialPresheaf (Opens X) := SimplicialPresheaf.eilenbergMacLane G.presheaf 0 ⊗ F
  let K : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool)
  have : SSet.KanComplex K := kanComplex_const _
  have hS := isIso_germ_top E x hx
  let FF : SimplicialPresheaf (Opens X) := F ⊗ F
  have hT := isIso_germ_top FF x hx
  let ιS := TopCat.Presheaf.germ (C := SSet.{u}) (X := X) E ⊤ x trivial
  let ιT := TopCat.Presheaf.germ (C := SSet.{u}) (X := X) FF ⊤ x trivial
  obtain ⟨b₀, b₁, hb⟩ := hG.exists_pair_ne
  obtain ⟨eV⟩ := eilenbergMacLane_zero_vertices A
  let e := (emZeroIso A).hom.app (op ⦋0⦌)
  let c := e (eV.symm b₀)
  let φ : (SSet.eilenbergMacLane A 0) _⦋0⦌ → ULift.{u} Bool := fun w => ⟨decide (w = c)⟩
  let gTop : E.obj (op ⊤) ⟶ K :=
    fst ((SimplicialPresheaf.eilenbergMacLane G.presheaf 0).obj (op ⊤)) (F.obj (op ⊤)) ≫
      (emZeroIso A).hom ≫ (Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom φ)
  let g : TopCat.Presheaf.stalk E x ⟶ K := inv ιS ≫ gTop
  obtain ⟨h, hh⟩ := (ha x K).1 g
  have key := eqvGen_app_zero_const hh
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let w (b : A) : (E.obj (op ⊤)) _⦋0⦌ := (eV.symm b, pt)
  have hg (b : A) : g.app _ (ιS.app _ (w b)) = φ (e (eV.symm b)) := by
    change (ιS ≫ g).app _ (w b) = _
    rw [IsIso.hom_inv_id_assoc]
    rfl
  have hT0 : Subsingleton ((TopCat.Presheaf.stalk FF x) _⦋0⦌) := by
    refine ⟨fun t t' => ?_⟩
    have h1 : ∀ t : (TopCat.Presheaf.stalk FF x) _⦋0⦌, t = ιT.app _ ((inv ιT).app _ t) :=
        fun t => by
      change t = (inv ιT ≫ ιT).app (op ⦋0⦌) t
      rw [IsIso.inv_hom_id]
      rfl
    rw [h1 t, h1 t']
    congr 1
    exact Prod.ext ((subsingleton_stdSimplex_zero _).elim _ _)
      ((subsingleton_stdSimplex_zero _).elim _ _)
  let f := (TopCat.Presheaf.stalkFunctor SSet.{u} x).map a.shear
  have hfe : (f ≫ h).app _ (ιS.app _ (w b₀)) = (f ≫ h).app _ (ιS.app _ (w b₁)) := by
    change h.app _ (f.app _ (ιS.app _ (w b₀))) = h.app _ (f.app _ (ιS.app _ (w b₁)))
    rw [hT0.elim (f.app _ (ιS.app _ (w b₀))) (f.app _ (ιS.app _ (w b₁)))]
  have hφ : φ (e (eV.symm b₀)) = φ (e (eV.symm b₁)) :=
    ((hg b₀).symm.trans (key _).symm).trans (hfe.trans ((key _).trans (hg b₁)))
  replace hφ := congrArg ULift.down hφ
  simp only [φ, c, decide_true, Bool.true_eq, decide_eq_true_eq] at hφ
  have := congrArg ((emZeroIso A).inv.app (op ⦋0⦌)) hφ
  simp only [e, Iso.hom_inv_id_app_apply, Equiv.apply_eq_iff_eq] at this
  exact hb this.symm

/-- The simplicial abelian group `Γ₀(A[n])`. -/
private noncomputable abbrev emGroup (A : AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialObject AddCommGrpCat.{u} :=
  Γ₀.obj ((HomologicalComplex.single AddCommGrpCat.{u} (ComplexShape.down ℕ) n).obj A)

/-- Negation on `K(G, n)`, levelwise `a ↦ -a`: an automorphism of the presheaf `K(G, n)`. -/
noncomputable def eilenbergMacLaneNeg (G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    SimplicialPresheaf.eilenbergMacLane G n ⟶ SimplicialPresheaf.eilenbergMacLane G n where
  app U :=
    { app m := TypeCat.ofHom fun a : (emGroup (G.obj U) n).obj m => -a
      naturality _ _ θ := by
        ext (a : (emGroup (G.obj U) n).obj _)
        exact (map_neg ((emGroup (G.obj U) n).map θ).hom a).symm }
  naturality _ _ f := by
    ext m (a : (emGroup (G.obj _) n).obj m)
    exact (map_neg ((Γ₀.map ((HomologicalComplex.single AddCommGrpCat.{u}
      (ComplexShape.down ℕ) n).map (G.map f))).app m).hom a).symm

private theorem eilenbergMacLaneNeg_comp_self (G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    eilenbergMacLaneNeg G n ≫ eilenbergMacLaneNeg G n = 𝟙 _ := by
  ext U m (a : (emGroup (G.obj U) n).obj m)
  exact neg_neg a

private instance (G : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (n : ℕ) :
    IsIso (eilenbergMacLaneNeg G n) :=
  ⟨⟨_, eilenbergMacLaneNeg_comp_self G n, eilenbergMacLaneNeg_comp_self G n⟩⟩

/-- An `n`-gerbe with its band twisted by `-1 ∈ Aut(G)`: the same simplicial presheaf, with the
action `a • s := (-a) • s`. -/
noncomputable def NGerbe.negBand {n : ℕ} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (P : SimplicialPresheaf.NGerbe n G) : SimplicialPresheaf.NGerbe n G where
  presheaf := P.presheaf
  band :=
    { act := (eilenbergMacLaneNeg G.presheaf n ▷ P.presheaf) ≫ P.band.act
      zero_act U m s := by
        change (P.band.act.app U).app m (-(0 : (emGroup (G.presheaf.obj U) n).obj m), s) = s
        rw [neg_zero]
        exact P.band.zero_act U m s
      add_act U m a b s := by
        change (P.band.act.app U).app m (-(a + b), s) =
          (P.band.act.app U).app m (-a, (P.band.act.app U).app m (-b, s))
        rw [neg_add]
        exact P.band.add_act U m _ _ s }
  isNStack := P.isNStack
  isWeakEquivalence_shear x := by
    have h (b : SimplicialPresheaf.EilenbergMacLaneAction G.presheaf n P.presheaf)
        (hb : b.act = (eilenbergMacLaneNeg G.presheaf n ▷ P.presheaf) ≫ P.band.act) :
        b.shear = (eilenbergMacLaneNeg G.presheaf n ▷ P.presheaf) ≫ P.band.shear := by
      simp only [SimplicialPresheaf.EilenbergMacLaneAction.shear, hb, comp_lift,
        whiskerRight_snd]
    rw [h _ rfl, Functor.map_comp]
    have : IsIso (eilenbergMacLaneNeg G.presheaf n ▷ P.presheaf) := inferInstance
    have := Functor.map_isIso (TopCat.Presheaf.stalkFunctor SSet.{u} x)
      (eilenbergMacLaneNeg G.presheaf n ▷ P.presheaf)
    exact isWeakEquivalence_iso_comp _ (P.isWeakEquivalence_shear x)
  nonempty_stalk := P.nonempty_stalk
  subsingleton_homotopyGroup := P.subsingleton_homotopyGroup

/-- The band is data: twisting the band of an `n`-gerbe by `-1 ∈ Aut(G)` gives an `n`-gerbe on
the same simplicial presheaf, whose action is `a • s := (-a) • s`. For `X = S²`, `G = ℤ/3` this
exchanges the classes `1` and `2 ∈ H²(S²; ℤ/3)`, so gerbes are classified with the band kept.
Catalogue: ht-def-n-gerbe, ht-def-gerbe-2. -/
theorem NGerbe.exists_neg_band {n : ℕ} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (P : SimplicialPresheaf.NGerbe n G) :
    ∃ (Q : SimplicialPresheaf.NGerbe n G) (h : Q.presheaf = P.presheaf),
      Q.band.act = (eilenbergMacLaneNeg G.presheaf n ▷ Q.presheaf) ≫
        (SimplicialPresheaf.eilenbergMacLane G.presheaf n ◁ eqToHom h) ≫ P.band.act ≫
          eqToHom h.symm :=
  ⟨NGerbe.negBand P, rfl, by
    ext U m x
    rfl⟩

/-- Remark (restates the field `NGerbe.Hom.comm`). A morphism of `n`-gerbes
preserves the band: `f (a • s) = a • f s` on sections over every open and in every simplicial
degree.
Catalogue: ht-def-n-gerbe. -/
theorem NGerbe.Hom.map_act {n : ℕ} {G : TopCat.Sheaf AddCommGrpCat.{u} X}
    {P Q : SimplicialPresheaf.NGerbe n G} (f : P ⟶ Q) (U : (Opens X)ᵒᵖ) (m : SimplexCategoryᵒᵖ)
    (a : ((SimplicialPresheaf.eilenbergMacLane G.presheaf n).obj U).obj m)
    (s : (P.presheaf.obj U).obj m) :
    ((f : SimplicialPresheaf.NGerbe.Hom P Q).hom.app U).app m ((P.band.act.app U).app m (a, s)) =
      (Q.band.act.app U).app m (a, ((f : SimplicialPresheaf.NGerbe.Hom P Q).hom.app U).app m s) :=
  congrArg (fun φ : ((SimplicialPresheaf.eilenbergMacLane G.presheaf n ⊗ P.presheaf).obj U).obj m ⟶
      (Q.presheaf.obj U).obj m => φ (a, s))
    (NatTrans.congr_app (NatTrans.congr_app (f : SimplicialPresheaf.NGerbe.Hom P Q).comm U) m)

/-- `F` is an `n`-gerbe (`IsNGerbe`) exactly when it underlies an `n`-gerbe with its band as data
(`NGerbe`).
Catalogue: ht-def-n-gerbe. -/
theorem isNGerbe_iff_exists_nGerbe (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (F : SimplicialPresheaf (Opens X)) :
    SimplicialPresheaf.IsNGerbe n G F ↔ ∃ P : SimplicialPresheaf.NGerbe n G, P.presheaf = F := by
  refine ⟨fun ⟨hs, ⟨a, ha⟩, hx⟩ => ⟨⟨F, a, hs, ha, fun x => (hx x).1, fun x => (hx x).2⟩, rfl⟩,
    ?_⟩
  rintro ⟨P, rfl⟩
  exact ⟨P.isNStack, ⟨P.band, P.isWeakEquivalence_shear⟩,
    fun x => ⟨P.nonempty_stalk x, P.subsingleton_homotopyGroup x⟩⟩

/-- `F` is a gerbe banded by `G` (`IsGerbe`) exactly when it underlies a gerbe with its band as
data (`Gerbe`).
Catalogue: ht-def-gerbe-2. -/
theorem isGerbe_iff_exists_gerbe (G : Type u) [CommGroup G] (F : SimplicialPresheaf (Opens X)) :
    SimplicialPresheaf.IsGerbe G F ↔ ∃ P : SimplicialPresheaf.Gerbe X G, P.presheaf = F :=
  isNGerbe_iff_exists_nGerbe 1 _ F

/-- The point presheaf over the empty space, with the projection band, as an `n`-gerbe banded by
any `G`: the degenerate inhabitant of `NGerbe`. -/
noncomputable def nGerbePointPresheaf [IsEmpty X] (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    SimplicialPresheaf.NGerbe n G where
  presheaf := pointPresheaf X
  band := projAction _ n _
  isNStack := isNStack_pointPresheaf n
  isWeakEquivalence_shear x := isEmptyElim x
  nonempty_stalk x := isEmptyElim x
  subsingleton_homotopyGroup x := isEmptyElim x

/-- Admission: over the empty space there is an `n`-gerbe banded by every `G`, and a gerbe banded
by every abelian group `G`.
Catalogue: ht-def-n-gerbe, ht-def-gerbe-2. -/
theorem nonempty_nGerbe_of_isEmpty [IsEmpty X] (n : ℕ) (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (G' : Type u) [CommGroup G'] :
    Nonempty (SimplicialPresheaf.NGerbe n G) ∧ Nonempty (SimplicialPresheaf.Gerbe X G') :=
  ⟨⟨nGerbePointPresheaf n G⟩, ⟨nGerbePointPresheaf 1 _⟩⟩

end NGerbe

section BG

variable (G : Type u) [Group G] {X : TopCat.{u}}

/-- Remark (about the constant presheaf `U ↦ BG`, not about `IsGerbe`): every
stalk of the constant simplicial presheaf `U ↦ BG` is `BG`, the stalk type expected of a gerbe
banded by `G`. That its stackification is the trivial gerbe is not proved here.
Catalogue: ht-def-gerbe-2. -/
theorem exists_isWeakEquivalence_stalk_const (x : X) :
    ∃ f : nerve (SingleObj G) ⟶ TopCat.Presheaf.stalk
      ((Functor.const (Opens X)ᵒᵖ).obj (nerve (SingleObj G)) : SimplicialPresheaf (Opens X)) x,
      SSet.IsWeakEquivalence f := by
  have : IsConnected (OpenNhds x)ᵒᵖ :=
    isConnected_of_isInitial _ (isTerminalTop (α := OpenNhds x)).op
  let e := (isColimitConstCocone (OpenNhds x)ᵒᵖ (nerve (SingleObj G))).coconePointUniqueUpToIso
    (colimit.isColimit _)
  refine ⟨e.hom, ?_⟩
  exact isWeakEquivalence_of_isIso e.hom

end BG

end HigherStack.Gerbe
