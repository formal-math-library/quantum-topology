import Canon.AlgebraicTopology.Quasicategory.Shape.LocallyConstant
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Geometry.RingedSpace.Stalks
import Mathlib.CategoryTheory.Enriched.FunctorCategory

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  TopologicalSpace Opposite Topology

namespace LocallyConstant.Sanity

/-- The sheaf of locally constant (continuous) `ℤ`-valued functions on any space is constant
with value `ℤ`, through the constant functions; in particular on a connected space. -/
theorem isConstantOn_continuous_int (X : TopCat.{0}) :
    (TopCat.subsheafToTypes (TopCat.continuousLocal X ℤ)).IsConstantOn ⊤ := by
  refine ⟨ℤ, fun n => (⟨fun _ => n, continuous_const⟩ :
    {f : (⊤ : Opens X) → ℤ // Continuous f}), fun x hx => ⟨fun a b hab => ?_, fun g => ?_⟩⟩
  · obtain ⟨W, hW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq
      (TopCat.subsheafToTypes (TopCat.continuousLocal X ℤ)).presheaf x hx hx _ _ hab
    exact congrArg (fun s : {f : W → ℤ // Continuous f} => s.1 ⟨x, hW⟩) e
  · obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      (TopCat.subsheafToTypes (TopCat.continuousLocal X ℤ)).presheaf g
    have hs : Continuous s.1 := s.2
    let n : ℤ := s.1 ⟨x, hU⟩
    let W : Opens X := ⟨Subtype.val '' (s.1 ⁻¹' {n}), U.isOpen.isOpenMap_subtype_val _
      (hs.isOpen_preimage _ (show IsOpen ({n} : Set ℤ) from isOpen_discrete _))⟩
    have hxW : x ∈ W := ⟨⟨x, hU⟩, rfl, rfl⟩
    have hWU : W ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.2
    have h1 := TopCat.Presheaf.germ_res_apply
      (TopCat.subsheafToTypes (TopCat.continuousLocal X ℤ)).presheaf (homOfLE le_top : W ⟶ ⊤) x hxW
      (⟨fun _ => n, continuous_const⟩ : {f : (⊤ : Opens X) → ℤ // Continuous f})
    have h2 := TopCat.Presheaf.germ_res_apply
      (TopCat.subsheafToTypes (TopCat.continuousLocal X ℤ)).presheaf (homOfLE hWU) x hxW s
    refine ⟨n, h1.symm.trans (Eq.trans ?_ h2)⟩
    congr 1
    apply Subtype.ext
    funext y
    obtain ⟨y, z, hz, rfl⟩ := y
    exact hz.symm

/-- The family `T true = ∅`, `T false = pt` over `Bool`. -/
def boolFamily : TopCat.of Bool → Type := fun b => cond b PEmpty PUnit

/-- The sheaf of sections of `boolFamily` on the discrete space `Bool`. -/
noncomputable abbrev boolSheaf : (TopCat.of Bool).Sheaf Type :=
  TopCat.sheafToTypes (TopCat.of Bool) boolFamily

/-- Non-instance: the sheaf with stalks `∅` at `true` and `pt` at `false` is not constant. -/
theorem not_isConstantOn_boolSheaf : ¬ boolSheaf.IsConstantOn ⊤ := by
  rintro ⟨A, η, h⟩
  let V : Opens (TopCat.of Bool) := ⟨{false}, isOpen_discrete _⟩
  have s : ∀ y : V, boolFamily y := fun y => by
    obtain ⟨y, hy⟩ := y
    obtain rfl : y = false := hy
    exact PUnit.unit
  obtain ⟨a, -⟩ := (h false trivial).2 (boolSheaf.presheaf.germ V false (Set.mem_singleton _) s)
  have f : ∀ y : (⊤ : Opens (TopCat.of Bool)), boolFamily y := η a
  exact PEmpty.elim (f ⟨true, trivial⟩)

/-- Characterisation: every sheaf of sets on a discrete space is locally constant (on `{x}`, with
`A = F({x})`). -/
theorem isLocallyConstantOfSets_of_discrete {X : TopCat.{u}} [DiscreteTopology X]
    (F : X.Sheaf (Type u)) : F.IsLocallyConstantOfSets := fun x => by
  let U : Opens X := ⟨{x}, isOpen_discrete _⟩
  have hU : ∀ W : Opens X, x ∈ W → U ≤ W := fun W hW y hy => by
    obtain rfl : y = x := hy
    exact hW
  have key : ∀ (W : Opens X) (hW : x ∈ W) (i : W ⟶ U) (s : F.presheaf.obj (op U)),
      F.presheaf.map (homOfLE (hU W hW)).op (F.presheaf.map i.op s) = s := by
    intro W hW i s
    rw [← Functor.map_comp_apply, ← op_comp,
      Subsingleton.elim (homOfLE (hU W hW) ≫ i) (𝟙 U), op_id, Functor.map_id_apply]
  refine ⟨U, Set.mem_singleton x, F.presheaf.obj (op U), id, fun y hy => ?_⟩
  have hyx : y = x := hy
  refine ⟨fun s t hst => ?_, fun g => ?_⟩
  · obtain ⟨W, hW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq F.presheaf y hy hy s t hst
    have hxW : x ∈ W := hyx ▸ hW
    rw [← key W hxW iU s, ← key W hxW iU t, e, Subsingleton.elim iV iU]
  · obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf g
    exact ⟨F.presheaf.map (homOfLE (hU V (hyx ▸ hV))).op s,
      TopCat.Presheaf.germ_res_apply _ _ _ _ _⟩

/-- Test (analogue of the double cover of `S¹`): a sheaf that is locally constant but not
constant. -/
theorem boolSheaf_isLocallyConstant_not_isConstant :
    boolSheaf.IsLocallyConstantOfSets ∧ ¬ boolSheaf.IsConstantOn ⊤ :=
  ⟨isLocallyConstantOfSets_of_discrete _, not_isConstantOn_boolSheaf⟩

/-- The family `T p = PLift p` over the Sierpiński space `Prop`. -/
def sierpinskiFamily : TopCat.of Prop → Type := fun p => PLift p

/-- The sheaf of sections of `sierpinskiFamily`. -/
noncomputable abbrev sierpinskiSheaf : (TopCat.of Prop).Sheaf Type :=
  TopCat.sheafToTypes (TopCat.of Prop) sierpinskiFamily

/-- Non-instance: on the Sierpiński space, the sheaf with stalks `pt` at the open point and `∅` at
the closed point is not locally constant: every neighbourhood of `False` is the whole space. -/
theorem not_isLocallyConstantOfSets_sierpinskiSheaf :
    ¬ sierpinskiSheaf.IsLocallyConstantOfSets := by
  intro h
  obtain ⟨U, hU, A, η, hb⟩ := h False
  have hT : True ∈ U := by
    have hN : (U : Set Prop) ∈ 𝓝 False := U.isOpen.mem_nhds hU
    rw [nhds_false, Filter.mem_top] at hN
    change True ∈ (U : Set Prop)
    rw [hN]
    trivial
  let V : Opens (TopCat.of Prop) := ⟨{True}, isOpen_singleton_true⟩
  have s : ∀ y : V, sierpinskiFamily y := fun y => ⟨of_eq_true y.2⟩
  obtain ⟨a, -⟩ := (hb True hT).2 (sierpinskiSheaf.presheaf.germ V True rfl s)
  have f : ∀ y : U, sierpinskiFamily y := η a
  exact (f ⟨False, hU⟩).down

/-- For the constant presheaf at `A`, `a ↦ germ_x a` is a bijection `A → A_x`. -/
theorem bijective_germ_const {X : TopCat.{u}} (A : Type u) (x : X) (hx : x ∈ (⊤ : Opens X)) :
    Function.Bijective fun a : A =>
      TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x hx a := by
  refine ⟨fun a b h => ?_, fun g => ?_⟩
  · obtain ⟨W, -, iU, iV, e⟩ := TopCat.Presheaf.germ_eq ((Functor.const (Opens X)ᵒᵖ).obj A)
      (U := ⊤) (V := ⊤) x hx hx a b h
    exact e
  · obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq ((Functor.const (Opens X)ᵒᵖ).obj A) g
    exact ⟨s, (TopCat.Presheaf.germ_res_apply ((Functor.const (Opens X)ᵒᵖ).obj A)
      (homOfLE le_top : U ⟶ ⊤) x hU s).symm⟩

/-- Agreement with Mathlib: a sheaf of sets is constant in the source's stalkwise sense iff it is
constant in Mathlib's sense (`Sheaf.IsConstant`). -/
theorem isConstantOn_top_iff_isConstant {X : TopCat.{u}} (F : X.Sheaf (Type u)) :
    F.IsConstantOn ⊤ ↔ F.IsConstant (Opens.grothendieckTopology X) := by
  constructor
  · rintro ⟨A, η, h⟩
    let φ : (Functor.const (Opens X)ᵒᵖ).obj A ⟶ F.presheaf :=
      { app V := ↾fun a => F.presheaf.map (homOfLE le_top : unop V ⟶ ⊤).op (η a)
        naturality V W i := by
          ext a
          change F.presheaf.map _ (η a) = F.presheaf.map i (F.presheaf.map _ (η a))
          rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
          rfl }
    let J := Opens.grothendieckTopology X
    let ψ : (constantSheaf J (Type u)).obj A ⟶ F :=
      Sheaf.homEquiv.symm (sheafifyLift J φ F.property)
    have hψ : toSheafify J _ ≫ ψ.hom = φ := toSheafify_sheafifyLift J φ F.property
    have hst (x : X) : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map ψ.hom) := by
      have hx : x ∈ (⊤ : Opens X) := trivial
      have h1 := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u)
        ((Functor.const (Opens X)ᵒᵖ).obj A)
      have hφ : Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type u) x).map φ) := by
        have e : (fun a => (TopCat.Presheaf.stalkFunctor (Type u) x).map φ
            (TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x hx a)) =
            fun a => F.presheaf.germ ⊤ x hx (η a) := funext fun a => by
          rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
          change F.presheaf.germ ⊤ x hx (F.presheaf.map (𝟙 (op ⊤)) (η a)) = _
          rw [F.presheaf.map_id]
          rfl
        refine (Function.Bijective.of_comp_iff _ (bijective_germ_const A x hx)).1 ?_
        have hb := h x hx
        rw [← e] at hb
        exact hb
      have hcomp := ConcreteCategory.congr_hom
        (((TopCat.Presheaf.stalkFunctor (Type u) x).map_comp _ _).symm.trans
          (congrArg (TopCat.Presheaf.stalkFunctor (Type u) x).map hψ))
      rw [isIso_iff_bijective]
      refine (Function.Bijective.of_comp_iff _ ((isIso_iff_bijective _).1 h1)).1 ?_
      convert hφ using 1
      funext y
      exact hcomp y
    have : IsIso ψ := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψ
    exact ⟨⟨A, ⟨asIso ψ⟩⟩⟩
  · rintro ⟨⟨A, ⟨e⟩⟩⟩
    let g := toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj A) ≫
      e.hom.hom
    refine ⟨A, fun a => g.app (op ⊤) a, fun x hx => ?_⟩
    have he : IsIso ((TopCat.Presheaf.stalkFunctor (Type u) x).map e.hom.hom) :=
      have : IsIso e.hom.hom :=
        Iso.isIso_hom ((sheafToPresheaf (Opens.grothendieckTopology X) (Type u)).mapIso e)
      inferInstance
    have h1 := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u)
      ((Functor.const (Opens X)ᵒᵖ).obj A)
    have hg : Function.Bijective ((TopCat.Presheaf.stalkFunctor (Type u) x).map g) := by
      have hcomp := ConcreteCategory.congr_hom
        ((TopCat.Presheaf.stalkFunctor (Type u) x).map_comp (toSheafify _ _) e.hom.hom)
      convert ((isIso_iff_bijective _).1 he).comp ((isIso_iff_bijective _).1 h1) using 1
      funext y
      exact hcomp y
    have hc : (fun a => F.presheaf.germ ⊤ x hx (g.app (op ⊤) a)) =
        (TopCat.Presheaf.stalkFunctor (Type u) x).map g ∘ fun a =>
          TopCat.Presheaf.germ ((Functor.const (Opens X)ᵒᵖ).obj A) ⊤ x hx a :=
      funext fun a => (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).symm
    exact (congrArg Function.Bijective hc).mpr (hg.comp (bijective_germ_const A x hx))

/-- `F|_U` is constant on `U` iff the restricted sheaf `U.sheafRestrict.obj F` on the space
`U` is constant on `⊤` (stalks of the restriction are stalks of `F`, `restrictStalkIso`). -/
theorem isConstantOn_iff_restrict {X : TopCat.{u}} (F : X.Sheaf (Type u)) (U : Opens X) :
    F.IsConstantOn U ↔ TopCat.Sheaf.IsConstantOn (X := TopCat.of U) (U.sheafRestrict.obj F) ⊤ := by
  let G : (TopCat.of U).Sheaf (Type u) := U.sheafRestrict.obj F
  let P : AlgebraicGeometry.PresheafedSpace (Type u) := ⟨X, F.presheaf⟩
  have hU := U.isOpenEmbedding
  have le1 : hU.functor.obj ⊤ ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have le2 : U ≤ hU.functor.obj ⊤ := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
  have key (y : U) (s : F.presheaf.obj (op (hU.functor.obj ⊤))) :
      (P.restrictStalkIso hU y).hom (G.presheaf.germ ⊤ y trivial s) =
        F.presheaf.germ (hU.functor.obj ⊤) y.1 ⟨y, trivial, rfl⟩ s :=
    AlgebraicGeometry.PresheafedSpace.restrictStalkIso_hom_eq_germ_apply P hU ⊤ y trivial s
  have bij (y : U) : Function.Bijective (P.restrictStalkIso hU y).hom :=
    (isIso_iff_bijective _).1 inferInstance
  constructor
  · rintro ⟨A, η, h⟩
    refine ⟨A, fun a => F.presheaf.map (homOfLE le1).op (η a), fun y _ => ?_⟩
    have e : (fun a => F.presheaf.germ U y.1 y.2 (η a)) =
        (P.restrictStalkIso hU y).hom ∘
          fun a => G.presheaf.germ ⊤ y trivial (F.presheaf.map (homOfLE le1).op (η a)) :=
      funext fun a =>
        ((F.presheaf.germ_res_apply (homOfLE le1) y.1 ⟨y, trivial, rfl⟩ (η a)).symm.trans
          (key y _).symm)
    exact (Function.Bijective.of_comp_iff' (bij y) _).1
      ((congrArg Function.Bijective e).mp (h y.1 y.2))
  · rintro ⟨A, η, h⟩
    refine ⟨A, fun a => F.presheaf.map (homOfLE le2).op (η a), fun x hx => ?_⟩
    have e : (fun a => F.presheaf.germ U x hx (F.presheaf.map (homOfLE le2).op (η a))) =
        (P.restrictStalkIso hU ⟨x, hx⟩).hom ∘ fun a => G.presheaf.germ ⊤ ⟨x, hx⟩ trivial (η a) :=
      funext fun a =>
        (F.presheaf.germ_res_apply (homOfLE le2) x hx (η a)).trans (key ⟨x, hx⟩ _).symm
    exact (congrArg Function.Bijective e).mpr ((bij _).comp (h ⟨x, hx⟩ trivial))

/-- Agreement with Canon: for sheaves of sets, `IsLocallyConstantOfSets` is the imported
`TopCat.Sheaf.IsLocallyConstant` (rt-def-local-system-2) at `D = Type u`. -/
theorem isLocallyConstantOfSets_iff_isLocallyConstant {X : TopCat.{u}} (F : X.Sheaf (Type u)) :
    F.IsLocallyConstantOfSets ↔ F.IsLocallyConstant :=
  forall_congr' fun _ => exists_congr fun U => and_congr_right fun _ =>
    (isConstantOn_iff_restrict F U).trans (isConstantOn_top_iff_isConstant _)

/-- Degenerate case (decided by the definition): on the empty open every sheaf is constant (`A = ∅`). -/
theorem isConstantOn_bot {X : TopCat.{u}} (F : X.Sheaf (Type u)) : F.IsConstantOn ⊥ :=
  ⟨PEmpty, PEmpty.elim, fun _ hx => hx.elim⟩

/-- The empty simplicial set. -/
def emptySSet : SSet.{w} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex (every horn has a vertex). -/
instance kanComplex_emptySSet : KanComplex emptySSet.{w} :=
  KanComplex.iff.2 fun _ i f _ ↦
    PEmpty.elim ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The vertex of the point `𝟙_ SSet`. -/
noncomputable def pt : (𝟙_ SSet.{w}) _⦋0⦌ := yonedaEquiv (toUnit Δ[0])

/-- A weak equivalence onto a simplicial set with a vertex has a source with a vertex. -/
theorem nonempty_of_isWeakEquivalence {A B : SSet.{w}} (f : A ⟶ B) (h : IsWeakEquivalence f)
    (b : B _⦋0⦌) : Nonempty (A _⦋0⦌) := by
  by_contra hA
  have hA' : IsEmpty (A _⦋0⦌) := not_nonempty_iff.1 hA
  let g : A ⟶ emptySSet :=
    { app n := ↾fun x ↦ (hA'.false (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)).elim
      naturality m _ _ := by
        ext x; exact (hA'.false (A.map (SimplexCategory.const ⦋0⦌ m.unop 0).op x)).elim }
  obtain ⟨k, -⟩ := (h emptySSet).1 g
  exact PEmpty.elim (k.app _ b)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {A B : SSet.{w}} (f : A ⟶ B) [IsIso f] :
    IsWeakEquivalence f := by
  intro K _
  have key : ∀ a b : A ⟶ K, Relation.EqvGen (fun a b : A ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b →
      Relation.EqvGen (fun a b : B ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (inv f ≫ a) (inv f ≫ b) := by
    intro a b hab
    induction hab with
    | rel a b r =>
      obtain ⟨H⟩ := r
      exact Relation.EqvGen.rel _ _ ⟨RelativeMorphism.Homotopy.precomp H
        (RelativeMorphism.botEquiv.symm (inv f)) (Subcomplex.isInitialBot.hom_ext _ _)⟩
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]; exact Relation.EqvGen.refl g
  · simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- `Map(A, B)` has at most one simplex in each degree if `B` does. -/
theorem subsingleton_eHom {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n)) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) A B).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext a; exact (hB _).elim _ _⟩

/-- A simplicial set with a vertex map and subsingleton simplices is terminal. -/
theorem isIso_toUnit {A : SSet.{w}} (s : 𝟙_ SSet.{w} ⟶ A) (hA : ∀ n, Subsingleton (A.obj n)) :
    IsIso (toUnit A) :=
  ⟨⟨s, by ext n a; exact (hA n).elim _ _, toUnit_unique _ _⟩⟩

/-- `(𝟙, g) : A → A ⊗ B` is a weak equivalence if `B` has subsingleton simplices. -/
theorem isWeakEquivalence_lift_id {A B : SSet.{w}} (g : A ⟶ B)
    (hB : ∀ n, Subsingleton (B.obj n)) : IsWeakEquivalence (lift (𝟙 A) g) := by
  have : IsIso (lift (𝟙 A) g) := ⟨⟨fst _ _, lift_fst _ _, by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, Category.comp_id, lift_fst, Category.id_comp]
    · ext n a; exact (hB _).elim _ _⟩⟩
  exact isWeakEquivalence_of_isIso _

/-- The terminal Kan complex `Map(Δ⁰, *)`. -/
noncomputable abbrev pointK : SSet.{w} := (ihom (Δ[0] : SSet.{w})).obj (⊤_ SSet.{w})

/-- `pointK` is a Kan complex. -/
instance kanComplex_pointK : KanComplex pointK.{w} :=
  inferInstanceAs (KanComplex ((ihom (Δ[0] : SSet.{w})).obj (⊤_ SSet.{w})))

/-- `pointK` is terminal. -/
noncomputable def isTerminal_pointK : IsTerminal pointK.{w} :=
  IsTerminal.isTerminalObj (ihom (Δ[0] : SSet.{w})) _ terminalIsTerminal

/-- `pointK` has one simplex in each degree at most. -/
theorem subsingleton_pointK (n : SimplexCategoryᵒᵖ) : Subsingleton (pointK.{w}.obj n) := by
  induction n using Opposite.rec with | op n =>
  exact ⟨fun _ _ => yonedaEquiv.symm.injective (isTerminal_pointK.hom_ext _ _)⟩

/-- The vertex of `pointK`. -/
noncomputable def vertexK : pointK.{w} _⦋0⦌ := yonedaEquiv (isTerminal_pointK.from _)

/-- `pointK` is final in `S`: every `Map(d, pointK)` is contractible. -/
theorem isFinal_pointK (d : SSet.{w}) :
    IsWeakEquivalence (toUnit (EnrichedCategory.Hom (V := SSet.{w}) d pointK.{w})) := by
  have := isIso_toUnit (eHomEquiv SSet.{w} (isTerminal_pointK.from d))
    (subsingleton_eHom subsingleton_pointK)
  exact isWeakEquivalence_of_isIso _

/-- A map into `Map(∅, ∅)` is unique. -/
theorem hom_ext_eHom_emptySSet {A : SSet.{w}}
    (f g : A ⟶ EnrichedCategory.Hom (V := SSet.{w}) emptySSet.{w} emptySSet.{w}) : f = g := by
  ext n a
  exact Functor.functorHom_ext fun _ _ => by ext x; exact x.elim

/-- The simplicial functor `S → S` constant at the empty simplicial set. -/
noncomputable def constEmpty : EnrichedFunctor SSet.{w} SSet.{w} SSet.{w} where
  obj _ := emptySSet
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{w} emptySSet
  map_id _ := hom_ext_eHom_emptySSet _ _
  map_comp _ _ _ := hom_ext_eHom_emptySSet _ _

/-- A point has a subsingleton realisation. -/
theorem subsingleton_toTop {K : SSet.{0}} (v : K _⦋0⦌)
    (hK : ∀ n, Subsingleton (K.obj n)) : Subsingleton |K| := by
  let e : K ≅ Δ[0] :=
    { hom := stdSimplex.isTerminalObj₀.from K
      inv := yonedaEquiv.symm v
      hom_inv_id := by ext n a; exact (hK n).elim _ _
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso e)).toEquiv.subsingleton

/-- A subsingleton space has trivial homotopy groups. -/
theorem isConnective_of_subsingleton {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (k : ℕ) (x : X) : IsConnective k x := fun i _ => ⟨fun a b => by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin i) x) a
  obtain ⟨g, rfl⟩ := Quotient.exists_rep (s := GenLoop.Homotopic.setoid (Fin i) x) b
  have : f = g := GenLoop.ext _ _ fun _ => Subsingleton.elim _ _
  rw [this]⟩

/-- Agreement: in `S`, the vertices of `Sh(L) = Map(t, L)` are the maps `t → L`. -/
theorem shape_id_vertices (t L : SSet.{w}) :
    Nonempty (((EnrichedFunctor.id SSet.{w} SSet.{w}).shape t).obj L _⦋0⦌ ≃ (t ⟶ L)) :=
  ⟨(unitHomEquiv _).symm.trans (eHomEquiv SSet.{w} (X := t) (Y := L)).symm⟩

/-- Non-instance: for `π^*` constant at `∅`, the shape at `t = Δ⁰` has no vertex at any `L`. -/
theorem isEmpty_shape_constEmpty (L : SSet.{w}) :
    IsEmpty ((constEmpty.{w}.shape (Δ[0] : SSet.{w})).obj L _⦋0⦌) :=
  ⟨fun v => PEmpty.elim (((eHomEquiv SSet.{w} (X := (Δ[0] : SSet.{w})) (Y := emptySSet)).symm
    ((unitHomEquiv _).symm v)).app _ (yonedaEquiv (𝟙 _)))⟩

/-- The ∞-topos `S` (`S/K` at `K = Δ⁰`) has constant shape, corepresented by the point. -/
theorem hasConstantShape_spaces : (EnrichedFunctor.id SSet.{w} SSet.{w}).HasConstantShape :=
  ⟨pointK.{w}, isFinal_pointK, pointK.{w}, kanComplex_pointK, eId SSet.{w} pointK.{w}, fun L _ => by
    change IsWeakEquivalence (𝟙 _ ≫ (λ_ _).inv ≫ eId SSet.{w} pointK.{w} ▷ _ ≫
      eComp SSet.{w} pointK.{w} pointK.{w} L)
    rw [e_id_comp, Category.comp_id]; exact isWeakEquivalence_of_isIso (𝟙 _)⟩

/-- Non-instance: for `π^*` constant at `∅`, no final object has constant shape (a final object
has a vertex, so it maps to no `π^* K = ∅`). -/
theorem not_hasConstantShape_constEmpty : ¬ constEmpty.{w}.HasConstantShape := by
  rintro ⟨t, ht, K, _, η, -⟩
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (ht Δ[0]) pt
  have f : (Δ[0] : SSet.{w}) ⟶ t := (eHomEquiv SSet.{w}).symm ((unitHomEquiv _).symm v)
  have g : t ⟶ emptySSet.{w} := (eHomEquiv SSet.{w}).symm η
  exact PEmpty.elim ((f ≫ g).app _ (yonedaEquiv (𝟙 _)))

/-- An ∞-topos locally of constant shape with a final
object has constant shape. -/
theorem IsLocallyOfConstantShape.hasConstantShape {X : Type*} [EnrichedCategory SSet.{w} X]
    {π : EnrichedFunctor SSet.{w} SSet.{w} X} (h : π.IsLocallyOfConstantShape) (t : X)
    (ht : ∀ d : X, IsWeakEquivalence (toUnit (EnrichedCategory.Hom (V := SSet.{w}) d t))) :
    π.HasConstantShape :=
  ⟨t, ht, h t⟩

/-- Non-instance: for `π^*` constant at `∅`, the object `Δ⁰` does not have constant shape. -/
theorem not_isLocallyOfConstantShape_constEmpty :
    ¬ constEmpty.{w}.IsLocallyOfConstantShape := fun h => by
  obtain ⟨K, -, η, -⟩ := h Δ[0]
  exact PEmpty.elim (((eHomEquiv SSet.{w}).symm η).app _ (yonedaEquiv (𝟙 _)))

/-- In `S` (`π^* = id`), every Kan complex is a constant object. -/
theorem isConstantObject_spaces (F : SSet.{w}) [KanComplex F] :
    (EnrichedFunctor.id SSet.{w} SSet.{w}).IsConstantObject F :=
  ⟨F, inferInstance, 𝟙 _, fun d => by
    change IsWeakEquivalence (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
      (𝟙 (ForgetEnrichment.of SSet.{w} F)))
    rw [eHomWhiskerLeft_id]; exact isWeakEquivalence_of_isIso _⟩

/-- Non-instance: for `π^*` constant at `∅`, the point is not a constant object (a map
`∅ → pt` is not an equivalence, although one exists). -/
theorem not_isConstantObject_constEmpty : ¬ constEmpty.{w}.IsConstantObject pointK.{w} := by
  rintro ⟨K, -, e, he⟩
  obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (he pointK) (unitHomEquiv _ (eId SSet.{w} _))
  have g : pointK.{w} ⟶ emptySSet.{w} := (eHomEquiv SSet.{w}).symm ((unitHomEquiv _).symm v)
  exact PEmpty.elim (g.app _ vertexK)

/-- In `S` (`π^* = id`), the local trivialisation of a Kan complex `F` over the final
object: one covering object `pointK`, fibre `F`, product `F × pointK = F`. -/
noncomputable def localTrivializationSpaces (F : SSet.{w}) [KanComplex F] :
    (EnrichedFunctor.id SSet.{w} SSet.{w}).LocalTrivialization pointK F :=
  have hprod : ∀ d : SSet.{w}, IsWeakEquivalence
      (lift (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
        (𝟙 (ForgetEnrichment.of SSet.{w} F)))
        (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
          (ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (isTerminal_pointK.from F))))) :=
    fun d => by
      rw [eHomWhiskerLeft_id]
      exact isWeakEquivalence_lift_id _ (subsingleton_eHom subsingleton_pointK)
  { ι := PUnit.{w + 1}
    U := fun _ => pointK
    covers := fun _ _ h => h PUnit.unit
    K := fun _ => F
    kan := fun _ => inferInstance
    P := fun _ => F
    toF := fun _ => 𝟙 _
    toU := fun _ => ForgetEnrichment.homOf SSet.{w}
      (eHomEquiv SSet.{w} (isTerminal_pointK.from F))
    toK := fun _ => 𝟙 _
    isProduct_F := fun _ d => hprod d
    isProduct_K := fun _ d => hprod d }

/-- In `S`, every Kan complex is locally constant, trivialised over the final object. -/
theorem isLocallyConstantObject_spaces (F : SSet.{w}) [KanComplex F] :
    (EnrichedFunctor.id SSet.{w} SSet.{w}).IsLocallyConstantObject isFinal_pointK F :=
  ⟨localTrivializationSpaces F⟩

/-- The discrete simplicial set on two points, `|boolK| = S⁰`. -/
def boolK : SSet.{w} := (Functor.const _).obj (ULift.{w} Bool)

/-- Precomposing a map into `boolK` with a simplicial operator keeps its value. -/
theorem yonedaEquiv_map_comp_boolK {m n : SimplexCategory} (θ : m ⟶ n)
    (k : stdSimplex.obj n ⟶ boolK.{w}) :
    yonedaEquiv (SSet.stdSimplex.map θ ≫ k) = yonedaEquiv k :=
  (uliftYonedaEquiv_naturality k θ.op).symm

/-- The discrete simplicial set on two points is a Kan complex (a horn filler is the
common value of the faces). -/
instance kanComplex_boolK : KanComplex boolK.{w} := by
  refine KanComplex.iff.2 fun n i f hf ↦ ?_
  have hval : ∀ j hj j' hj', yonedaEquiv (f j hj) = yonedaEquiv (f j' hj') := by
    cases n with
    | zero =>
      intro j hj j' hj'
      have h1 := Fin.val_injective.ne hj
      have h2 := Fin.val_injective.ne hj'
      have : j = j' := Fin.ext (by omega)
      subst this
      rfl
    | succ n =>
      have step : ∀ j hj k hk, j < k → yonedaEquiv (f j hj) = yonedaEquiv (f k hk) :=
        fun j hj k hk hjk ↦
          (yonedaEquiv_map_comp_boolK (SimplexCategory.δ _) (f j hj)).symm.trans
            ((congrArg yonedaEquiv (hf j k hj hk hjk)).trans
              (yonedaEquiv_map_comp_boolK (SimplexCategory.δ _) (f k hk)))
      intro j hj j' hj'
      rcases lt_trichotomy j j' with h | rfl | h
      · exact step _ _ _ _ h
      · rfl
      · exact (step _ _ _ _ h).symm
  refine ⟨(yonedaEquiv (X := boolK) (n := ⦋n + 1⦌)).symm
    (yonedaEquiv (f (i.succAbove 0) (Fin.succAbove_ne i 0)) : ULift.{w} Bool),
    fun j hj ↦ yonedaEquiv.injective ?_⟩
  exact (yonedaEquiv_map_comp_boolK (SimplexCategory.δ j) _).trans
    ((Equiv.apply_symm_apply _ _).trans (hval _ _ _ _))

noncomputable def localTrivialization_boolK :
    (EnrichedFunctor.id SSet.{0} SSet.{0}).LocalTrivialization pointK boolK :=
  localTrivializationSpaces boolK

/-- `Map(d, A ⊗ B) → Map(d, A) × Map(d, B)`, induced by the projections, is an
isomorphism. -/
theorem isIso_lift_eHomWhiskerLeft_fst_snd (d A B : SSet.{w}) :
    IsIso (lift (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
        (ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (fst A B))))
      (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
        (ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (snd A B))))) := by
  have key : ∀ n, IsIso ((lift (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
        (ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (fst A B))))
      (eHomWhiskerLeft SSet.{w} (ForgetEnrichment.of SSet.{w} d)
        (ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (snd A B))))).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun φ ψ h => Functor.functorHom_ext fun c a => ?_, fun ⟨α, β⟩ => ?_⟩
    · have h1 := ConcreteCategory.congr_hom (congrArg (fun p => p.1.app c a) h)
      have h2 := ConcreteCategory.congr_hom (congrArg (fun p => p.2.app c a) h)
      ext x
      exact Prod.ext (h1 x) (h2 x)
    · refine ⟨⟨fun c a => ↾fun x => (α.app c a x, β.app c a x), fun f a => ?_⟩, rfl⟩
      ext x
      have h1 := ConcreteCategory.congr_hom (α.naturality f a) x
      have h2 := ConcreteCategory.congr_hom (β.naturality f a) x
      exact Prod.ext h1 h2
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ key

/-- The vertex `b` of `boolK`, as a map from the point. -/
def boolKVertex (b : Bool) : 𝟙_ SSet.{w} ⟶ boolK.{w} where
  app _ := ↾fun _ => ⟨b⟩
  naturality _ _ _ := rfl

/-- Example: in the ∞-topos `S` (`π^* = id`, final object `pointK`), a Kan complex `F`
trivialised over the two-point cover `U = S⁰ = boolK`, with `P = F × S⁰`, projections `fst`,
`snd`, `fst` and fibre `K = F`. The cover is nontrivial (`S⁰ → pt` is not an equivalence) and
the product cones are genuine (Lurie, Higher Algebra, Definition A.1.12). -/
noncomputable def localTrivializationProd (F : SSet.{w}) [KanComplex F] :
    (EnrichedFunctor.id SSet.{w} SSet.{w}).LocalTrivialization pointK F where
  ι := PUnit
  U _ := boolK
  covers _ _ h := ⟨eHomEquiv SSet.{w} (toUnit pointK ≫ boolKVertex true ≫
    (eHomEquiv SSet.{w}).symm (h PUnit.unit).some)⟩
  K _ := F
  kan _ := inferInstance
  P _ := F ⊗ boolK
  toF _ := ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (fst F boolK))
  toU _ := ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (snd F boolK))
  toK _ := ForgetEnrichment.homOf SSet.{w} (eHomEquiv SSet.{w} (fst F boolK))
  isProduct_F _ d :=
    have := isIso_lift_eHomWhiskerLeft_fst_snd d F boolK
    isWeakEquivalence_of_isIso _
  isProduct_K _ d :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_lift_eHomWhiskerLeft_fst_snd d F boolK)

/-- Non-instance (the finality hypothesis bites): the empty simplicial set is not final in `S`
(`Map(Δ⁰, ∅)` has no vertex), so `IsLocallyConstantObject` cannot be stated over `t = ∅`, where
the empty family would cover. -/
theorem not_isFinal_emptySSet :
    ¬ ∀ d : SSet.{w},
      IsWeakEquivalence (toUnit (EnrichedCategory.Hom (V := SSet.{w}) d emptySSet)) :=
  fun h => by
    obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (h Δ[0]) pt
    exact PEmpty.elim (((eHomEquiv SSet.{w}).symm ((unitHomEquiv _).symm v)).app _
      (yonedaEquiv (𝟙 _)))

/-- Every `Map(d, ∅)` is `(-1)`-truncated. -/
theorem isTruncatedKan_eHom_emptySSet (d : SSet.{0}) :
    IsTruncatedKan (-1) (EnrichedCategory.Hom (V := SSet.{0}) d emptySSet) :=
  ⟨fun h => absurd h (by norm_num), fun v i _ => by
    have := subsingleton_toTop v
      (subsingleton_eHom (fun _ => inferInstanceAs (Subsingleton PEmpty)))
    exact isConnective_of_subsingleton (i + 1) _ i (Nat.lt_succ_self i)⟩

/-- Non-instance: over the final object of `S`, the empty family does not cover (`∅` is
`(-1)`-truncated, receives maps from no `U_α` vacuously, and no map from the point). -/
theorem nonempty_ι_of_localTrivialization {F : SSet.{0}}
    (T : (EnrichedFunctor.id SSet.{0} SSet.{0}).LocalTrivialization pointK F) : Nonempty T.ι := by
  by_contra h
  obtain ⟨v⟩ := T.covers emptySSet isTruncatedKan_eHom_emptySSet
    (fun i => (h ⟨i⟩).elim)
  exact PEmpty.elim (((eHomEquiv SSet.{0}).symm v).app _ vertexK)

/-- Non-instance: for `π^*` constant at `∅` (final object `pointK`), the point is not locally
constant: each `U_α` maps to `π^* K_α = ∅`, so the `(-1)`-truncated `∅` would receive a map from
the final object. -/
theorem not_isLocallyConstantObject_constEmpty :
    ¬ constEmpty.{0}.IsLocallyConstantObject isFinal_pointK pointK := by
  rintro ⟨T⟩
  have hz : ∀ d : SSet.{0},
      IsTruncatedKan (-1) (EnrichedCategory.Hom (V := SSet.{0}) d emptySSet) :=
    fun d => ⟨fun h => absurd h (by norm_num), fun v i _ => by
      have := subsingleton_toTop v
        (subsingleton_eHom (fun _ => inferInstanceAs (Subsingleton PEmpty)))
      exact isConnective_of_subsingleton (i + 1) _ i (Nat.lt_succ_self i)⟩
  have hU : ∀ i, Nonempty (𝟙_ SSet.{0} ⟶ EnrichedCategory.Hom (V := SSet.{0}) (T.U i) emptySSet) :=
    fun i => by
    obtain ⟨v⟩ := nonempty_of_isWeakEquivalence _ (T.isProduct_F i (T.U i))
      (unitHomEquiv _ (lift (eHomEquiv SSet.{0} (C := SSet.{0}) (isTerminal_pointK.from (T.U i)))
        (eId SSet.{0} (T.U i))))
    exact ⟨(unitHomEquiv _).symm v ≫
      eHomWhiskerLeft SSet.{0} (ForgetEnrichment.of SSet.{0} (T.U i)) (T.toK i)⟩
  obtain ⟨w⟩ := T.covers emptySSet hz hU
  exact PEmpty.elim (((eHomEquiv SSet.{0}).symm w).app _ vertexK)

/-- Characterisation (HA A.1.8, (2) ⇒ (1)): an ∞-topos carrying `π_! ⊣ π^*` is locally of constant
shape, with `U` corepresented by `π_! U`. -/
theorem CanonicalGeometricMorphism.isLocallyOfConstantShape {X : Type*}
    [EnrichedCategory SSet.{w} X] {π : EnrichedFunctor SSet.{w} SSet.{w} X} {t : X}
    (ψ : π.CanonicalGeometricMorphism t) : π.IsLocallyOfConstantShape :=
  fun U => ⟨ψ.shriek.obj U, ψ.shriek_kan U, ψ.unit U, fun L _ => ψ.isLeftAdjoint U L⟩

/-- Characterisation: `ψ_! 1 = (π_! 1 → π_! 1)` is the identity, the final object of
`S/π_! 1`. -/
theorem CanonicalGeometricMorphism.psiShriek_final_hom {X : Type*}
    [EnrichedCategory SSet.{w} X] {π : EnrichedFunctor SSet.{w} SSet.{w} X} {t : X}
    (ψ : π.CanonicalGeometricMorphism t) : (ψ.psiShriek t).hom = 𝟙 _ := by
  have h : (ψ.isTerminal t).from (𝟙_ SSet.{w}) = eId SSet.{w} t := (ψ.isTerminal t).hom_ext _ _
  change (eHomEquiv SSet.{w}).symm ((ψ.isTerminal t).from _ ≫ ψ.shriek.map t t) = 𝟙 _
  rw [h, ψ.shriek.map_id, ← eHomEquiv_id, Equiv.symm_apply_apply]

/-- The map out of the empty simplicial set. -/
def fromEmptySSet (L : SSet.{w}) : emptySSet.{w} ⟶ L where
  app _ := ↾fun x => PEmpty.elim x
  naturality _ _ _ := by ext x; exact x.elim

/-- `Map(∅, L)` has one simplex in each degree at most. -/
theorem subsingleton_eHom_emptySSet (L : SSet.{w}) (n) :
    Subsingleton ((EnrichedCategory.Hom (V := SSet.{w}) emptySSet.{w} L).obj n) :=
  ⟨fun _ _ => Functor.functorHom_ext fun _ _ => by ext x; exact x.elim⟩

/-- Maps into a simplicial set with subsingleton simplices are equal. -/
theorem hom_ext_of_subsingleton {A B : SSet.{w}} (hB : ∀ n, Subsingleton (B.obj n))
    (f g : A ⟶ B) : f = g := by
  ext n a; exact (hB n).elim _ _

/-- A map between two objects into which maps are unique, the source with a vertex, is an
isomorphism, hence a weak equivalence. -/
theorem isWeakEquivalence_of_hom_ext {A B : SSet.{w}} (f : A ⟶ B) (s : 𝟙_ SSet.{w} ⟶ A)
    (hA : ∀ (Z : SSet.{w}) (g h : Z ⟶ A), g = h) (hB : ∀ (Z : SSet.{w}) (g h : Z ⟶ B), g = h) :
    IsWeakEquivalence f :=
  have : IsIso f := ⟨⟨toUnit B ≫ s, hA _ _ _, hB _ _ _⟩⟩
  isWeakEquivalence_of_isIso f

/-- The simplicial functor `S → S` constant at the point `pointK`. -/
noncomputable def constPoint : EnrichedFunctor SSet.{w} SSet.{w} SSet.{w} where
  obj _ := pointK
  map _ _ := CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{w} pointK
  map_id _ := hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK) _ _
  map_comp _ _ _ := hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK) _ _

/-- `Map(U, pointK)` is terminal. -/
noncomputable def isTerminal_eHom_pointK (U : SSet.{w}) :
    IsTerminal (EnrichedCategory.Hom (V := SSet.{w}) U pointK.{w}) :=
  IsTerminal.ofUniqueHom (fun A => toUnit A ≫ eHomEquiv SSet.{w} (isTerminal_pointK.from U))
    (fun _ _ => hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK) _ _)

/-- Degenerate: for `π^*` constant at the point (`X = SSet`, final object `pointK`), `π_!` is
constant at `∅` and `ψ^*` is constant at the point. Every mapping space involved is a point. -/
noncomputable def canonicalGeometricMorphism_constPoint :
    constPoint.{w}.CanonicalGeometricMorphism pointK where
  shriek := constEmpty
  shriek_kan _ := kanComplex_emptySSet
  unit U := eHomEquiv SSet.{w} (isTerminal_pointK.from U)
  isLeftAdjoint U L _ := isWeakEquivalence_of_hom_ext _
    (eHomEquiv SSet.{w} (fromEmptySSet L))
    (fun _ => hom_ext_of_subsingleton (subsingleton_eHom_emptySSet L))
    (fun _ => hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK))
  unit_natural _ _ := hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK) _ _
  isTerminal U := isTerminal_eHom_pointK U
  psiStar _ := pointK
  counit {K} _ := fromEmptySSet K
  counit_comp _ := by ext n x; exact x.elim
  compare U {K} _ := pullback.lift (toUnit _ ≫ eHomEquiv SSet.{w} (fromEmptySSet K)) (toUnit _)
    (hom_ext_eHom_emptySSet _ _)
  compare_fst _ {K} _ := hom_ext_of_subsingleton (subsingleton_eHom_emptySSet K) _ _
  isRightAdjoint U {K} _ _ := isWeakEquivalence_of_hom_ext _
    (eHomEquiv SSet.{w} (isTerminal_pointK.from U))
    (fun _ => hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK))
    (fun _ _ _ => pullback.hom_ext
      (hom_ext_of_subsingleton (subsingleton_eHom_emptySSet K) _ _) (toUnit_unique _ _))

/-- Degenerate instance: for `π^*` constant at the point, every object has constant shape,
corepresented by the empty Kan complex (`Map(∅, L) = pt = Map(U, pt)`). -/
theorem isLocallyOfConstantShape_constPoint : constPoint.{w}.IsLocallyOfConstantShape :=
  fun U => ⟨emptySSet, kanComplex_emptySSet, eHomEquiv SSet.{w} (isTerminal_pointK.from U),
    fun L _ => isWeakEquivalence_of_hom_ext _ (eHomEquiv SSet.{w} (fromEmptySSet L))
      (fun _ => hom_ext_of_subsingleton (subsingleton_eHom_emptySSet L))
      (fun _ => hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK))⟩

/-- A witness: `ψ_! U` is the map out of the empty simplicial set (`π_! = ∅`). -/
theorem canonicalGeometricMorphism_constPoint_psiShriek (U : SSet.{w}) :
    canonicalGeometricMorphism_constPoint.psiShriek U = Over.mk (fromEmptySSet emptySSet.{w}) := by
  refine congrArg Over.mk ?_
  ext n x; exact x.elim

/-- The witness: `ψ^* p` is the point, for every `p`. -/
theorem canonicalGeometricMorphism_constPoint_psiStar {K : SSet.{w}} (p : K ⟶ emptySSet) :
    canonicalGeometricMorphism_constPoint.psiStar p = pointK := rfl

/-- Example: the counit `π_! ψ^* p = ∅ → K` is the map out of `∅`. -/
theorem canonicalGeometricMorphism_constPoint_counit {K : SSet.{w}} (p : K ⟶ emptySSet) :
    canonicalGeometricMorphism_constPoint.counit p = fromEmptySSet K := rfl

/-- Non-instance: for `π^*` constant at `∅` there is no canonical geometric morphism (the unit
`pointK → π^* π_! pointK = ∅` cannot exist). -/
theorem isEmpty_canonicalGeometricMorphism_constEmpty :
    IsEmpty (constEmpty.{w}.CanonicalGeometricMorphism pointK.{w}) :=
  ⟨fun ψ => PEmpty.elim (((eHomEquiv SSet.{w}).symm (ψ.unit pointK)).app _ vertexK)⟩

/-- Degenerate instance: for `π^*` constant at the point, a canonical geometric morphism exists
(`π_! = ∅`). -/
theorem nonempty_canonicalGeometricMorphism_constPoint :
    Nonempty (constPoint.{w}.CanonicalGeometricMorphism pointK.{w}) :=
  ⟨canonicalGeometricMorphism_constPoint⟩

section Discrete

open Enriched.FunctorCategory

attribute [local instance] Enriched.FunctorCategory.enrichedOrdinaryCategory

/-- Every morphism of `Discrete Bool` is an `eqToHom`. -/
theorem discrete_hom_eq_id {i j : Discrete Bool} (g : i ⟶ j) :
    ∃ h : i = j, g = eqToHom h := ⟨Discrete.ext (Discrete.eq_of_hom g), Subsingleton.elim _ _⟩

/-- The constant-diagram simplicial functor `π^* : S → S/K ≃ S^K` at the discrete
`K = {0, 1}`, with `S^K = Discrete Bool ⥤ S` enriched by Mathlib's
`Enriched.FunctorCategory.enrichedOrdinaryCategory`. -/
noncomputable def constDiag : EnrichedFunctor SSet.{0} SSet.{0} (Discrete Bool ⥤ SSet.{0}) where
  obj L := (Functor.const _).obj L
  map L L' := end_.lift (fun _ => 𝟙 (EnrichedCategory.Hom (V := SSet.{0}) L L')) fun i j g => by
    obtain ⟨rfl, rfl⟩ := discrete_hom_eq_id g
    simp only [eqToHom_refl, Discrete.functor_map_id, op_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  map_id L := end_.hom_ext fun j => by
    change eId SSet.{0} L ≫ _ ≫ _ = enrichedId SSet.{0} _ ≫ _
    rw [enrichedId_π]
    erw [end_.lift_π, Category.comp_id]
    rfl
  map_comp L L' L'' := end_.hom_ext fun j => by
    change _ = _ ≫ enrichedComp SSet.{0} _ _ _ ≫ _
    rw [enrichedComp_π, Category.assoc]
    erw [end_.lift_π, Category.comp_id, tensorHom_comp_tensorHom_assoc, end_.lift_π, end_.lift_π,
      id_tensorHom_id, Category.id_comp]
    rfl

/-- The constant diagram at the point is final in `S^{Bool}`. -/
theorem isFinal_constDiag_pointK (d : Discrete Bool ⥤ SSet.{0}) :
    IsWeakEquivalence (toUnit (EnrichedCategory.Hom (V := SSet.{0}) d (constDiag.obj pointK))) :=
  isWeakEquivalence_of_hom_ext _
    (homEquiv SSet.{0} (C := SSet.{0}) (J := Discrete Bool) (F₁ := d) (F₂ := constDiag.obj pointK)
      { app _ := isTerminal_pointK.from _, naturality _ _ _ := isTerminal_pointK.hom_ext _ _ })
    (fun _ _ _ => end_.hom_ext fun _ =>
      hom_ext_of_subsingleton (subsingleton_eHom subsingleton_pointK) _ _)
    (fun _ _ _ => toUnit_unique _ _)

/-- The two vertices `Δ⁰ → S⁰`, as a map of constant diagrams over `Bool` (the intended
corepresenting vertex of `Map(t, π^* S⁰)` for the case `K = S⁰`). -/
noncomputable def vertexDiag : constDiag.obj pointK.{0} ⟶ constDiag.obj boolK where
  app j := toUnit pointK ≫ boolKVertex j.as
  naturality i j g := by
    obtain ⟨rfl, rfl⟩ := discrete_hom_eq_id g
    simp only [eqToHom_refl, Discrete.functor_map_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Composing with `homEquiv τ` and reading at `j` is precomposition with `τ.app j`. -/
theorem homEquiv_whiskerRight_enrichedComp_π {F₁ F₂ F₃ : Discrete Bool ⥤ SSet.{0}}
    (τ : F₁ ⟶ F₂) (j : Discrete Bool) :
    (λ_ _).inv ≫ homEquiv SSet.{0} τ ▷ _ ≫ enrichedComp SSet.{0} F₁ F₂ F₃ ≫ end_.π _ j =
      end_.π _ j ≫ eHomWhiskerRight SSet.{0} (τ.app j) (F₃.obj j) := by
  rw [enrichedComp_π, tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, homEquiv_apply_π,
    ← whisker_exchange_assoc, id_whiskerLeft, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]
  rfl

/-- `constDiag.map` read at `j` is the identity of `Map(L, L')`. -/
theorem constDiag_map_π (L L' : SSet.{0}) (j : Discrete Bool) :
    constDiag.map L L' ≫ end_.π _ j = 𝟙 _ := by
  dsimp only [constDiag]
  exact end_.lift_π _ _ j

/-- `f ↦ π^* f ∘ vertexDiag`, read at `j : Bool`, is precomposition with the vertex `j`. -/
theorem constDiag_corep_π (L : SSet.{0}) (j : Discrete Bool) :
    (constDiag.map boolK L ≫ (λ_ _).inv ≫ eHomEquiv SSet.{0} vertexDiag ▷ _ ≫
      eComp SSet.{0} (constDiag.obj pointK) (constDiag.obj boolK) (constDiag.obj L)) ≫
        end_.π _ j = eHomWhiskerRight SSet.{0} (vertexDiag.app j) L := by
  simp only [Category.assoc]
  erw [homEquiv_whiskerRight_enrichedComp_π, reassoc_of% (constDiag_map_π boolK L j),
    Category.id_comp]
  rfl

/-- The vertex of `pointK` in degree `d`. -/
noncomputable def pointKAt (d : SimplexCategoryᵒᵖ) : pointK.{w}.obj d :=
  pointK.map (SimplexCategory.const d.unop ⦋0⦌ 0).op vertexK

/-- The projection `Map(const pt, const L) → Map(pt, L)` at `j : Bool`. -/
noncomputable abbrev projDiag (L : SSet.{0}) (j : Discrete Bool) :
    EnrichedCategory.Hom (V := SSet.{0}) (constDiag.obj pointK.{0}) (constDiag.obj L) ⟶
      EnrichedCategory.Hom (V := SSet.{0}) pointK.{0} L :=
  end_.π _ j

/-- The inverse of `Map(S⁰, L) → Map(const pt, const L)`: the pair of maps `pt → L` read
as one map `S⁰ → L`. -/
noncomputable def constDiagCorepInv (L : SSet.{0}) :
    EnrichedCategory.Hom (V := SSet.{0}) (constDiag.obj pointK.{0}) (constDiag.obj L) ⟶
      EnrichedCategory.Hom (V := SSet.{0}) boolK.{0} L where
  app n := ↾fun x =>
    { app d a := ↾fun s => ((projDiag L ⟨s.down⟩).app n x).app d a (pointKAt d)
      naturality {d d'} f a := by
        ext s
        have h := ConcreteCategory.congr_hom (((projDiag L ⟨s.down⟩).app n x).naturality f a)
          (pointKAt d)
        have e : pointKAt d' = pointK.map f (pointKAt d) := (subsingleton_pointK d').elim _ _
        exact (congrArg (ConcreteCategory.hom (((projDiag L ⟨s.down⟩).app n x).app d'
          ((Opposite.unop (coyoneda.rightOp.obj n)).map f a))) e).trans h }
  naturality n n' g := by
    ext x
    refine Functor.functorHom_ext fun d a => ?_
    ext s
    have h := ConcreteCategory.congr_hom ((projDiag L ⟨s.down⟩).naturality g) x
    exact congrArg (fun y : (EnrichedCategory.Hom (V := SSet.{0}) pointK.{0} L).obj n' =>
      ConcreteCategory.hom (y.app d a) (pointKAt d)) h

/-- `Map(S⁰, L) → Map(const pt, const L)`, `f ↦ π^* f ∘ vertexDiag`, is an isomorphism
(both sides are `L × L`). -/
theorem isIso_constDiag_corep (L : SSet.{0}) :
    IsIso (constDiag.map boolK L ≫ (λ_ _).inv ≫ eHomEquiv SSet.{0} vertexDiag ▷ _ ≫
      eComp SSet.{0} (constDiag.obj pointK) (constDiag.obj boolK) (constDiag.obj L)) := by
  refine ⟨⟨constDiagCorepInv L, ?_, end_.hom_ext fun j => ?_⟩⟩
  · ext n x
    refine Functor.functorHom_ext fun d a => ?_
    ext s
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (constDiag_corep_π L ⟨s.down⟩) n) x
    exact congrArg (fun y : (EnrichedCategory.Hom (V := SSet.{0}) pointK.{0} L).obj n =>
      ConcreteCategory.hom (y.app d a) (pointKAt d)) h
  · ext n x
    refine Functor.functorHom_ext fun d a => ?_
    ext p
    obtain rfl : p = pointKAt d := (subsingleton_pointK d).elim _ _
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (constDiag_corep_π L j) n)
      ((constDiagCorepInv L).app n x)
    refine (congrArg (fun y : (EnrichedCategory.Hom (V := SSet.{0}) pointK.{0} L).obj n =>
      ConcreteCategory.hom (y.app d a) (pointKAt d)) h).trans ?_
    rfl

/-- Test (HA A.1.1, `S/K ≃ S^K` at the discrete `K = {0, 1}`): the final object
`constDiag.obj pointK` has constant shape, corepresented by `K = S⁰ = boolK` through `vertexDiag`:
`Map(S⁰, L) → Map(const pt, const L)` is an isomorphism, both sides being `L × L`. -/
theorem isOfConstantShape_constDiag_pointK :
    IsOfConstantShape constDiag (constDiag.obj pointK.{0}) :=
  ⟨boolK, kanComplex_boolK, eHomEquiv SSet.{0} vertexDiag, fun L _ =>
    have := isIso_constDiag_corep L
    isWeakEquivalence_of_isIso _⟩

/-- Test (HA A.1.1 at the discrete `K = {0, 1}`): `S/K ≃ S^K` has constant shape, with
`π_*π^*` corepresented by `K = S⁰`. -/
theorem hasConstantShape_constDiag : constDiag.HasConstantShape :=
  ⟨constDiag.obj pointK, isFinal_constDiag_pointK, isOfConstantShape_constDiag_pointK⟩

end Discrete

end LocallyConstant.Sanity
