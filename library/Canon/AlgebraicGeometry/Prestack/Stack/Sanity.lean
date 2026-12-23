import Canon.AlgebraicGeometry.Prestack.Stack
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Unramified.Basic

universe w v u

open CategoryTheory Opposite Limits TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

/-- Degenerate case: a `k`-space takes exactly one value on an empty `k`-scheme (the empty family
is an fpqc covering of `∅`).
Catalogue: rt-def-fpqc-sheaf-sets. -/
theorem KSpace.nonempty_unique_of_isEmpty {k : Type u} [Field k] (Z : KSpace.{w} k)
    (T : Over (Spec (CommRingCat.of k))) [IsEmpty T.left] :
    Nonempty (Unique (Z.obj.obj (op T))) := by
  have hmem : (⊥ : Sieve T) ∈ (Scheme.fpqcTopology.over (Spec (CommRingCat.of k))) T := by
    rw [GrothendieckTopology.mem_over_iff, OrderIso.map_bot, Scheme.fpqcTopology_eq_propQCTopology]
    exact Scheme.bot_mem_propQCTopology _
  obtain ⟨t, -, ht⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 Z.2 ⊥ hmem
    (by intro _ _ hf; simp only [Sieve.bot_apply] at hf)
    (by intro _ _ _ _ _ _ _ h₁; simp only [Sieve.bot_apply] at h₁)
  exact ⟨⟨⟨t⟩, fun s => ht s (by intro _ _ hf; simp only [Sieve.bot_apply] at hf)⟩⟩

/-- Every `k`-space is a sheaf for the fppf topology (which is coarser than the fpqc one).
Catalogue: rt-def-fpqc-sheaf-sets. -/
theorem KSpace.isSheaf_fppf {k : Type u} [Field k] (Z : KSpace.{w} k) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over (Spec (CommRingCat.of k))) Z.obj :=
  (isSheaf_iff_isSheaf_of_type _ _).2 (Presieve.isSheaf_of_le _
    (fun Y _ hS => Scheme.fppfTopology_le_fpqcTopology Y.left hS)
    ((isSheaf_iff_isSheaf_of_type _ _).1 Z.2))

/-- A morphism `p : T ⟶ Spec R` factors as `T → Spec Γ(T, O_T) → Spec R` through the ring
map `R ≅ Γ(Spec R, O) → Γ(T, O_T)`. -/
theorem Scheme.eq_toSpecΓ_comp_Spec_map {T : Scheme.{u}} {R : CommRingCat.{u}} (p : T ⟶ Spec R) :
    p = T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ p.appTop) := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    Iso.inv_hom_id, Spec.map_id, Category.comp_id]

namespace ConnectiveCommAlgebraModel

variable {k : Type u} [Field k] (M : ConnectiveCommAlgebraModel k)

/-- Agreement: a stack in the library's sense (`IsStack`, étale descent for all families) is a
stack for the étale topology.
Catalogue: rt-def-stack. -/
theorem isStackFor_etale_of_isStack {Y : M.Alg ⥤ Type u} (h : M.IsStack Y) :
    M.IsStackFor M.etale Y :=
  fun S ι Si f hf => h S ι Si f ⟨hf.2.1, hf.2.2⟩

/-- A stack for the flat (fpqc) topology is a stack for the étale topology.
Catalogue: rt-def-stack. -/
theorem isStackFor_etale_of_flat {Y : M.Alg ⥤ Type u} (h : M.IsStackFor M.flat Y) :
    M.IsStackFor M.etale Y :=
  fun S ι Si f hf => h S ι Si f ⟨hf.1, fun i => ⟨(hf.2.1 i).1, trivial⟩, hf.2.2⟩

/-- Degenerate case: a stack takes a one-point value on an affine `S` whose classical truncation
`Spec H⁰(S)` is empty (the empty family is a covering of `S`).
Catalogue: rt-def-stack. -/
theorem nonempty_unique_of_isEmpty {P : MorphismProperty M.AffineScheme} {Y : M.Alg ⥤ Type u}
    (hY : M.IsStackFor P Y) (S : M.AffineScheme)
    (hS : IsEmpty (Spec (M.H0.obj S.unop).right)) : Nonempty (Unique (Y.obj S.unop)) := by
  have h := hY S PEmpty (fun i => i.elim) (fun i => i.elim)
    ⟨inferInstance, fun i => i.elim, fun x => isEmptyElim x⟩
  rw [Presieve.isSheafFor_arrows_iff] at h
  obtain ⟨t, -, ht⟩ := h (fun i => i.elim) (fun i => i.elim)
  exact ⟨⟨⟨t⟩, fun s => ht s (fun i => i.elim)⟩⟩

/-- Non-example: the empty prestack is not a stack, for any `P`: the `0`-coconnective algebra
with `H⁰ = 0` (from `isEquivalence_H0_coconn_zero`) has empty classical truncation.
Catalogue: rt-def-stack. -/
theorem not_isStackFor_empty (P : MorphismProperty M.AffineScheme) :
    ¬ M.IsStackFor P ((Functor.const M.Alg).obj PEmpty.{u + 1}) := by
  intro h
  have := M.isEquivalence_H0_coconn_zero
  let T : Under (CommRingCat.of k) := Under.mk (CommRingCat.ofHom (algebraMap k PUnit.{u + 1}))
  let B := (M.ι 0 ⋙ M.H0).objPreimage T
  let e :=
    ((Under.forget _).mapIso ((M.ι 0 ⋙ M.H0).objObjPreimageIso T)).commRingCatIsoToRingEquiv
  have : Subsingleton (M.H0.obj ((M.ι 0).obj B)).right :=
    @Equiv.subsingleton _ PUnit.{u + 1} e.toEquiv _
  obtain ⟨⟨t⟩⟩ := M.nonempty_unique_of_isEmpty h (op ((M.ι 0).obj B))
    ⟨fun x => x.2.ne_top (Subsingleton.elim _ _)⟩
  exact t.default.elim

/-- `L(Y)` is a stack for every prestack `Y`.
Catalogue: rt-def-sheafification-functor. -/
theorem isStackFor_sheafify (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackFor P))] (Y : M.Alg ⥤ Type u) :
    M.IsStackFor P ((M.sheafify P).obj Y) :=
  ((reflector (ObjectProperty.ι (M.IsStackFor P))).obj Y).property

/-- `L(Y) ≅ Y` for a stack `Y`: the unit `Y → L(Y)` is an isomorphism.
Catalogue: rt-def-sheafification-functor. -/
theorem nonempty_sheafify_iso (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackFor P))] {Y : M.Alg ⥤ Type u}
    (hY : M.IsStackFor P Y) : Nonempty ((M.sheafify P).obj Y ≅ Y) :=
  ⟨(asIso ((reflectorAdjunction (ObjectProperty.ι (M.IsStackFor P))).unit.app
    ((ObjectProperty.ι (M.IsStackFor P)).obj ⟨Y, hY⟩))).symm⟩

/-- GR's tautology: `L(g)` is an isomorphism iff `g : Y₁ → Y₂` is a local equivalence for stacks
(every stack sees `g` as a bijection `Hom(Y₂, Z) ≃ Hom(Y₁, Z)`).
Catalogue: rt-def-sheafification-functor. -/
theorem isIso_sheafify_map_iff (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackFor P))] {Y₁ Y₂ : M.Alg ⥤ Type u} (g : Y₁ ⟶ Y₂) :
    IsIso ((M.sheafify P).map g) ↔
      ObjectProperty.isLocal (C := M.Alg ⥤ Type u) (M.IsStackFor P) g := by
  have hP : (· ∈ Set.range (ObjectProperty.ι (M.IsStackFor P)).obj) = M.IsStackFor P := by
    funext Y
    exact propext ⟨fun ⟨Z, hZ⟩ => hZ ▸ Z.property, fun h => ⟨⟨Y, h⟩, rfl⟩⟩
  rw [← hP, ObjectProperty.isLocal_iff_isIso_map (reflectorAdjunction _)]
  change IsIso ((ObjectProperty.ι _).map ((reflector _).map g)) ↔ _
  exact ⟨fun _ => isIso_of_fully_faithful (ObjectProperty.ι (M.IsStackFor P)) _,
    fun _ => inferInstance⟩

/-- `≤nL(Y)` is an `n`-truncated stack for every `Y ∈ ≤nPreStk`.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem isStackForCoconnective_sheafify (n : ℕ) (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackForCoconnective n P))] (Y : M.CoconnectivePrestack n) :
    M.IsStackForCoconnective n P ((M.sheafifyCoconnective n P).obj Y) :=
  ((reflector (ObjectProperty.ι (M.IsStackForCoconnective n P))).obj Y).property

/-- `≤nL(Y) ≅ Y` for `Y ∈ ≤nStk`.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem nonempty_sheafifyCoconnective_iso (n : ℕ) (P : MorphismProperty M.AffineScheme)
    [Reflective (ObjectProperty.ι (M.IsStackForCoconnective n P))] {Y : M.CoconnectivePrestack n}
    (hY : M.IsStackForCoconnective n P Y) : Nonempty ((M.sheafifyCoconnective n P).obj Y ≅ Y) :=
  ⟨(asIso ((reflectorAdjunction (ObjectProperty.ι (M.IsStackForCoconnective n P))).unit.app
    ((ObjectProperty.ι (M.IsStackForCoconnective n P)).obj ⟨Y, hY⟩))).symm⟩

/-- Degenerate case: an `n`-truncated stack takes a one-point value on an `n`-coconnective affine
`S` whose classical truncation `Spec H⁰(S)` is empty (the empty family is a `≤n`-covering of `S`).
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem nonempty_unique_of_isEmpty_of_isStackForCoconnective {n : ℕ}
    {P : MorphismProperty M.AffineScheme} {Y : M.CoconnectivePrestack n}
    (hY : M.IsStackForCoconnective n P Y) (S : (M.Coconn n)ᵒᵖ)
    (hS : IsEmpty (Spec (M.H0.obj ((M.ι n).obj S.unop)).right)) :
    Nonempty (Unique (Y.obj S.unop)) := by
  have h := hY S PEmpty (fun i => i.elim) (fun i => i.elim)
    ⟨inferInstance, fun i => i.elim, fun x => (hS.false x).elim⟩
  rw [Presieve.isSheafFor_arrows_iff] at h
  obtain ⟨t, -, ht⟩ := h (fun i => i.elim) (fun i => i.elim)
  exact ⟨⟨⟨t⟩, fun s => ht s (fun i => i.elim)⟩⟩

/-- `Y ∈ ≤nPreStk` is in `≤nStk` as soon as its right Kan extension `Y ∘ τ^{≥-n}` to `Sch^aff`
is a stack: descent along `≤n`-coverings is descent along their images in `Sch^aff`.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem isStackForCoconnective_of_isStackFor_comp {n : ℕ} {P : MorphismProperty M.AffineScheme}
    {Y : M.CoconnectivePrestack n} (h : M.IsStackFor P (M.τ n ⋙ Y)) :
    M.IsStackForCoconnective n P Y := by
  have := (M.fullyFaithful n).full
  have := (M.fullyFaithful n).faithful
  obtain ⟨εi, hεi⟩ : ∃ εi : ∀ B : M.Coconn n, (M.τ n).obj ((M.ι n).obj B) ≅ B,
      ∀ B, (εi B).hom = (M.adj n).counit.app B := ⟨fun B => asIso _, fun _ => rfl⟩
  have nat : ∀ {B B' : M.Coconn n} (g : B ⟶ B'), (M.τ n).map ((M.ι n).map g) ≫
      (εi B').hom = (εi B).hom ≫ g := fun g => by
    rw [hεi, hεi]; exact (M.adj n).counit.naturality g
  have key : ∀ {B B' : M.Coconn n} (g : B ⟶ B'), (εi B).inv ≫
      (M.τ n).map ((M.ι n).map g) = g ≫ (εi B').inv := fun g => by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  intro S ι Si f hf
  have h' := h _ ι _ _ hf
  rw [Presieve.isSheafFor_arrows_iff] at h' ⊢
  intro x hx
  obtain ⟨t, ht, htu⟩ := h' (fun i => Y.map (εi (Si i).unop).inv (x i)) (by
    intro i j Z gi gj hij
    have hij' : (M.ι n).map (f i).unop ≫ gi.unop = (M.ι n).map (f j).unop ≫ gj.unop :=
      congrArg Quiver.Hom.unop hij
    have fac : ((εi (Si i).unop).inv ≫ (M.τ n).map gi.unop).op ≫ f i =
        ((εi (Si j).unop).inv ≫ (M.τ n).map gj.unop).op ≫ f j := by
      apply Quiver.Hom.unop_inj
      simp only [unop_comp, Quiver.Hom.unop_op, ← Category.assoc, ← key]
      simp only [Category.assoc, ← Functor.map_comp, hij']
    change Y.map ((M.τ n).map gi.unop) (Y.map (εi (Si i).unop).inv (x i)) =
      Y.map ((M.τ n).map gj.unop) (Y.map (εi (Si j).unop).inv (x j))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact hx i j _ _ _ fac)
  refine ⟨Y.map (εi S.unop).hom t, fun i => ?_, fun t₂ ht₂ => ?_⟩
  · have hti : Y.map ((M.τ n).map ((M.ι n).map (f i).unop)) t =
        Y.map (εi (Si i).unop).inv (x i) := ht i
    change Y.map (f i).unop (Y.map (εi S.unop).hom t) = x i
    rw [← Functor.map_comp_apply, ← nat, Functor.map_comp_apply, hti,
      ← Functor.map_comp_apply, Iso.inv_hom_id, Functor.map_id_apply]
  · have e := htu (Y.map (εi S.unop).inv t₂) (fun i => by
      change Y.map ((M.τ n).map ((M.ι n).map (f i).unop)) (Y.map (εi S.unop).inv t₂) = _
      rw [← Functor.map_comp_apply, key, Functor.map_comp_apply]
      exact congrArg _ (ht₂ i))
    rw [← e, ← Functor.map_comp_apply, Iso.inv_hom_id, Functor.map_id_apply]

/-- Test (the ordinary scheme `Spec k`): the representable `Hom(k, -)` of the initial algebra is
a derived stack.
Catalogue: rt-def-derived-stack. -/
theorem isDerivedStack_coyoneda_one : M.IsDerivedStack (coyoneda.obj (op M.one)) := by
  intro S ι Si f _ x _
  refine ⟨M.isInitial_one.to S.unop, ?_, fun _ _ => M.isInitial_one.hom_ext _ _⟩
  intro _ _ _
  exact M.isInitial_one.hom_ext _ _

/-- For `B` `0`-coconnective, `a ↦ H⁰(a)` is a bijection
`Hom(A, ι₀ B) ≃ Hom(H⁰(A), H⁰(ι₀ B))` (`τ₀ ⊣ ι₀`, `H⁰(A) ≅ H⁰(τ₀ A)` and `ι₀ ⋙ H⁰` an
equivalence). -/
theorem bijective_H0_map_ι_zero (A : M.Alg) (B : M.Coconn 0) :
    Function.Bijective fun a : A ⟶ (M.ι 0).obj B => M.H0.map a := by
  have := M.isEquivalence_H0_coconn_zero
  have := M.isIso_H0_unit 0 A
  have hfun : (fun a : A ⟶ (M.ι 0).obj B => M.H0.map a) =
      (fun g => M.H0.map ((M.adj 0).unit.app A) ≫ g) ∘ (fun b => (M.ι 0 ⋙ M.H0).map b) ∘
        ((M.adj 0).homEquiv A B).symm := by
    funext a
    simp only [Function.comp_apply, Functor.comp_map, ← Functor.map_comp]
    congr 1
    conv_lhs => rw [← ((M.adj 0).homEquiv A B).apply_symm_apply a]
    rw [Adjunction.homEquiv_unit]
  rw [hfun]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ (Equiv.bijective _))
  · exact ⟨fun g g' h => (cancel_epi _).1 h,
      fun g => ⟨inv (M.H0.map ((M.adj 0).unit.app A)) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  · exact ⟨(M.ι 0 ⋙ M.H0).map_injective, (M.ι 0 ⋙ M.H0).map_surjective⟩

/-- Test (an ordinary scheme `X`, as the functor `A ↦ Hom(Spec H⁰(A), X)` on connective
algebras): every scheme is a derived stack. A compatible family on an étale covering is
compatible on the scheme-theoretic covering `Spec H⁰(S i) → Spec H⁰(S)`, tested on
`0`-coconnective algebras realising `Γ(T, O_T)`; étale descent for maps to `X` is Mathlib's
subcanonical fppf topology.
Catalogue: rt-def-derived-stack. -/
theorem isDerivedStack_Spec_H0_yoneda (X : Scheme.{u}) :
    M.IsDerivedStack (((M.H0 ⋙ Under.forget _).op ⋙ Scheme.Spec).rightOp ⋙ yoneda.obj X) := by
  intro S ι Si f hf
  have := M.isEquivalence_H0_coconn_zero
  let ψ : ∀ i, (M.H0.obj S.unop).right ⟶ (M.H0.obj (Si i).unop).right :=
    fun i => (M.H0.map (f i).unop).right
  have hsch : Presieve.IsSheafFor (yoneda.obj X)
      (Presieve.ofArrows (fun i => Spec (M.H0.obj (Si i).unop).right) fun i => Spec.map (ψ i)) := by
    have hmem : Presieve.ofArrows _ (fun i => Spec.map (ψ i)) ∈
        Scheme.fppfPrecoverage (Spec (M.H0.obj S.unop).right) := by
      rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨hf.2.2, fun i => ?_⟩
      have : Etale (Spec.map (ψ i)) := (hf.2.1 i).2
      exact ⟨inferInstance, inferInstance⟩
    have hgen := Precoverage.generate_mem_toGrothendieck hmem
    exact (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fppfTopology) (yoneda.obj X)).isSheafFor _ hgen
  have key : ∀ y : ∀ i, Spec (M.H0.obj (Si i).unop).right ⟶ X,
      (∀ i j (Z : M.Alg) (a : (Si i).unop ⟶ Z) (b : (Si j).unop ⟶ Z),
        (f i).unop ≫ a = (f j).unop ≫ b →
          Spec.map (M.H0.map a).right ≫ y i = Spec.map (M.H0.map b).right ≫ y j) →
      Presieve.Arrows.Compatible (yoneda.obj X) (fun i => Spec.map (ψ i)) y := by
    intro y hy i j T p₁ p₂ hp
    let u := (Scheme.ΓSpecIso _).inv ≫ p₁.appTop
    let v := (Scheme.ΓSpecIso _).inv ≫ p₂.appTop
    have huv : ψ i ≫ u = ψ j ≫ v := by
      simp only [u, v, Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop, hp]
    let C : Under (CommRingCat.of k) := Under.mk ((M.H0.obj S.unop).hom ≫ ψ i ≫ u)
    let u' : M.H0.obj (Si i).unop ⟶ C := Under.homMk u (by
      simp only [C, Under.mk_hom, ψ, ← Category.assoc, Under.w])
    let v' : M.H0.obj (Si j).unop ⟶ C := Under.homMk v (by
      simp only [C, Under.mk_hom, huv, ψ, ← Category.assoc, Under.w])
    let B := (M.ι 0 ⋙ M.H0).objPreimage C
    let eB := (M.ι 0 ⋙ M.H0).objObjPreimageIso C
    obtain ⟨a, ha⟩ := (M.bijective_H0_map_ι_zero (Si i).unop B).2 (u' ≫ eB.inv)
    obtain ⟨b, hb⟩ := (M.bijective_H0_map_ι_zero (Si j).unop B).2 (v' ≫ eB.inv)
    have hab : (f i).unop ≫ a = (f j).unop ≫ b := by
      refine (M.bijective_H0_map_ι_zero S.unop B).1 ?_
      simp only [Functor.map_comp, ha, hb, ← Category.assoc]
      congr 1
      ext1
      exact huv
    have h := hy i j _ a b hab
    have : IsIso eB.inv.right := ((Under.forget _).mapIso eB.symm).isIso_hom
    simp only [ha, hb, Under.comp_right, Spec.map_comp, Category.assoc, cancel_epi,
      Under.homMk_right, u', v'] at h
    change p₁ ≫ y i = p₂ ≫ y j
    rw [Scheme.eq_toSpecΓ_comp_Spec_map p₁, Scheme.eq_toSpecΓ_comp_Spec_map p₂, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) h
  rw [Presieve.isSheafFor_arrows_iff] at hsch ⊢
  exact fun x hx =>
    hsch x (key x fun i j Z a b h => hx i j (op Z) a.op b.op (Quiver.Hom.unop_inj h))

/-- Agreement: a stack in the library's sense (`IsStack`) is a derived stack.
Catalogue: rt-def-derived-stack. -/
theorem isDerivedStack_of_isStack {X : M.Alg ⥤ Type u} (h : M.IsStack X) : M.IsDerivedStack X :=
  fun S ι Si f hf => h S ι Si f ⟨hf.2.1, hf.2.2⟩

/-- Finite families against the printed single covers (inside the printed domain): the constant
two-point prestack `A ↦ {0, 1}` satisfies descent for every single `P`-covering `S' → S`.
Catalogue: rt-def-stack. -/
theorem isSheafFor_const_two_of_isCovering_single (P : MorphismProperty M.AffineScheme)
    (S S' : M.AffineScheme) (f : S' ⟶ S) (_ : M.IsCovering P fun _ : PUnit.{u + 1} => f) :
    Presieve.IsSheafFor (unopUnop M.Alg ⋙ (Functor.const M.Alg).obj (ULift.{u} Bool))
      (Presieve.ofArrows (fun _ : PUnit.{u + 1} => S') fun _ => f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x _
  exact ⟨x PUnit.unit, fun _ => rfl, fun t ht => ht PUnit.unit⟩

/-- Finite families against the printed single covers (at the edge, `Y(∅) = {∗}`): the constant
two-point prestack `A ↦ {0, 1}` is not a stack, for any `P`: its value on an affine with empty
classical truncation has two points.
Catalogue: rt-def-stack. -/
theorem not_isStackFor_const_two (P : MorphismProperty M.AffineScheme) :
    ¬ M.IsStackFor P ((Functor.const M.Alg).obj (ULift.{u} Bool)) := by
  intro h
  have := M.isEquivalence_H0_coconn_zero
  let T : Under (CommRingCat.of k) := Under.mk (CommRingCat.ofHom (algebraMap k PUnit.{u + 1}))
  let B := (M.ι 0 ⋙ M.H0).objPreimage T
  let e :=
    ((Under.forget _).mapIso ((M.ι 0 ⋙ M.H0).objObjPreimageIso T)).commRingCatIsoToRingEquiv
  have : Subsingleton (M.H0.obj ((M.ι 0).obj B)).right :=
    @Equiv.subsingleton _ PUnit.{u + 1} e.toEquiv _
  obtain ⟨t⟩ := M.nonempty_unique_of_isEmpty h (op ((M.ι 0).obj B))
    ⟨fun x => x.2.ne_top (Subsingleton.elim _ _)⟩
  have h2 : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (t.uniq (ULift.up true)).trans (t.uniq (ULift.up false)).symm
  exact absurd (congrArg ULift.down h2) (by decide)

/-- `≤nStk`, finite families against the printed single covers (inside the printed domain): the
constant two-point `n`-coconnective prestack satisfies descent for every single `≤n`-covering.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem isSheafFor_const_two_coconnective_of_isCovering_single (n : ℕ)
    (P : MorphismProperty M.AffineScheme) (S S' : (M.Coconn n)ᵒᵖ) (f : S' ⟶ S)
    (_ : M.IsCovering P fun _ : PUnit.{u + 1} => (M.ι n).op.map f) :
    Presieve.IsSheafFor (unopUnop (M.Coconn n) ⋙ (Functor.const (M.Coconn n)).obj (ULift.{u} Bool))
      (Presieve.ofArrows (fun _ : PUnit.{u + 1} => S') fun _ => f) := by
  rw [Presieve.isSheafFor_arrows_iff]
  intro x _
  exact ⟨x PUnit.unit, fun _ => rfl, fun t ht => ht PUnit.unit⟩

/-- `≤nStk` at the edge (`Y(∅) = {∗}`): the constant two-point `n`-coconnective prestack is not an
`n`-truncated stack, for any `P`: its value on `τ^{≥-n}` of the zero algebra has two points.
Catalogue: rt-def-n-truncated-stacks-localization-functor-nl. -/
theorem not_isStackForCoconnective_const_two (n : ℕ) (P : MorphismProperty M.AffineScheme) :
    ¬ M.IsStackForCoconnective n P ((Functor.const (M.Coconn n)).obj (ULift.{u} Bool)) := by
  intro h
  have := M.isEquivalence_H0_coconn_zero
  let T : Under (CommRingCat.of k) := Under.mk (CommRingCat.ofHom (algebraMap k PUnit.{u + 1}))
  let B := (M.ι 0 ⋙ M.H0).objPreimage T
  let e :=
    ((Under.forget _).mapIso ((M.ι 0 ⋙ M.H0).objObjPreimageIso T)).commRingCatIsoToRingEquiv
  have h0 : Subsingleton (M.H0.obj ((M.ι 0).obj B)).right :=
    @Equiv.subsingleton _ PUnit.{u + 1} e.toEquiv _
  have := M.isIso_H0_unit n ((M.ι 0).obj B)
  let e' := ((Under.forget _).mapIso
    (asIso (M.H0.map ((M.adj n).unit.app ((M.ι 0).obj B))))).commRingCatIsoToRingEquiv
  have : Subsingleton (M.H0.obj ((M.ι n).obj ((M.τ n).obj ((M.ι 0).obj B)))).right :=
    @Equiv.subsingleton _ _ e'.symm.toEquiv h0
  obtain ⟨t⟩ := M.nonempty_unique_of_isEmpty_of_isStackForCoconnective h
    (op ((M.τ n).obj ((M.ι 0).obj B))) ⟨fun x => x.2.ne_top (Subsingleton.elim _ _)⟩
  have h2 : (ULift.up true : ULift.{u} Bool) = ULift.up false :=
    (t.uniq (ULift.up true)).trans (t.uniq (ULift.up false)).symm
  exact absurd (congrArg ULift.down h2) (by decide)

end ConnectiveCommAlgebraModel

/-- If the stalk map of `f` at `x` is surjective (e.g. `f` a closed immersion), the relative
tangent space `T_x(X/Y)` vanishes: `O_{X,x}` is formally unramified over `O_{Y,f x}`.
Catalogue: rt-def-tangent-space-algebraic-space-point. -/
theorem Scheme.Hom.subsingleton_tangentSpace_of_surjective {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (hs : Function.Surjective (f.stalkMap x).hom) : Subsingleton (f.TangentSpace x) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  have : Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId _ _) hs
  change Subsingleton (Module.Dual (IsLocalRing.ResidueField (X.presheaf.stalk x))
    (IsLocalRing.ResidueField (X.presheaf.stalk x) ⊗[X.presheaf.stalk x]
      KaehlerDifferential (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)))
  refine ⟨fun φ ψ => LinearMap.ext fun v => ?_⟩
  have hv : v = 0 := by
    induction v using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hv, map_zero, map_zero]

/-- Degenerate case: the relative tangent space of an open immersion (e.g. the identity) is zero.
Catalogue: rt-def-tangent-space-algebraic-space-point. -/
theorem Scheme.Hom.subsingleton_tangentSpace_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (x : X) : Subsingleton (f.TangentSpace x) :=
  have := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 x
  f.subsingleton_tangentSpace_of_surjective x (ConcreteCategory.bijective_of_isIso _).2

/-- Tangent vectors are derivations: `T_x(X/Y) ≃ Der_{O_{Y,f x}}(O_{X,x}, κ(x))` (base change
adjunction, then the universal property of `Ω`); this separates `T_x` from the zero module
(e.g. `d/dε` on `Spec k[ε] → Spec k`).
Catalogue: rt-def-tangent-space-algebraic-space-point. -/
theorem Scheme.Hom.nonempty_tangentSpace_linearEquiv_derivation {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) :
    letI := (f.stalkMap x).hom.toAlgebra
    Nonempty (f.TangentSpace x ≃ₗ[X.presheaf.stalk x]
      Derivation (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
        (IsLocalRing.ResidueField (X.presheaf.stalk x))) := by
  let _ := (f.stalkMap x).hom.toAlgebra
  exact ⟨((LinearMap.liftBaseChangeEquiv
    (IsLocalRing.ResidueField (X.presheaf.stalk x))).symm.restrictScalars
      (X.presheaf.stalk x)).trans (KaehlerDifferential.linearMapEquivDerivation _ _)⟩

/-- Isomorphisms of functors are local isomorphisms.
Catalogue: rt-def-local-isomorphism-functors. -/
theorem isEtaleLocalIsomorphism_of_isIso {S : Scheme.{u}} {Y₁ Y₂ : (Over S)ᵒᵖ ⥤ Type v}
    (g : Y₁ ⟶ Y₂) [IsIso g] : IsEtaleLocalIsomorphism g :=
  ⟨inferInstance, inferInstance⟩

/-- Non-instance: over a nonempty `S`, the map from the empty functor to the point is injective
but not a local isomorphism (no étale covering of `S` has a section of `∅`).
Catalogue: rt-def-local-isomorphism-functors. -/
theorem not_isEtaleLocalIsomorphism_empty {S : Scheme.{u}} (s : S) :
    ¬ IsEtaleLocalIsomorphism ((Functor.const (Over S)ᵒᵖ).map
      (TypeCat.ofHom (fun e : PEmpty.{v + 1} => e.elim) : PEmpty.{v + 1} ⟶ PUnit.{v + 1})) := by
  rintro ⟨-, h⟩
  have hmem := h.imageSieve_mem (U := Over.mk (𝟙 S)) PUnit.unit
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp
    ((GrothendieckTopology.mem_over_iff _ _).1 hmem)
  obtain ⟨i, -⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1 𝒰.mem₀).1 s
  have hi := h𝒰 _ _ (Presieve.ofArrows.mk i)
  rw [Sieve.overEquiv_iff] at hi
  obtain ⟨t, -⟩ := hi
  exact PEmpty.elim t

/-- A representable functor `h_Y` is universally corepresented by `Y` via the identity.
Catalogue: rt-def-universally-corepresents-functor. -/
theorem universallyCorepresents_id {S : Scheme.{u}} (Y : Over S) :
    UniversallyCorepresents (𝟙 (yoneda.obj Y)) := by
  intro V h Z
  refine ⟨fun a b hab => yoneda.map_injective ((cancel_epi _).1 hab), fun ψ =>
    ⟨yoneda.preimage (inv (pullback.snd (𝟙 (yoneda.obj Y)) (yoneda.map h)) ≫ ψ), ?_⟩⟩
  simp only [Functor.map_preimage, IsIso.hom_inv_id_assoc]

/-- A universal corepresentation is a corepresentation (base change along `𝟙 Y`): every map
`F → Z` factors uniquely through `φ`.
Catalogue: rt-def-universally-corepresents-functor. -/
theorem UniversallyCorepresents.corepresents {S : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u}
    {Y : Over S} {φ : F ⟶ yoneda.obj Y} (hφ : UniversallyCorepresents φ) (Z : Over S) :
    Function.Bijective fun g : Y ⟶ Z => φ ≫ yoneda.map g := by
  have hc := hφ Y (𝟙 Y) Z
  have hsnd : pullback.snd φ (yoneda.map (𝟙 Y)) = pullback.fst φ (yoneda.map (𝟙 Y)) ≫ φ := by
    rw [pullback.condition]
    exact (Category.comp_id _).symm.trans
      (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)
  simp only [hsnd, Category.assoc] at hc
  refine ⟨fun a b hab => hc.1 (congrArg (pullback.fst φ (yoneda.map (𝟙 Y)) ≫ ·) hab), fun ψ => ?_⟩
  obtain ⟨a, ha⟩ := hc.2 (pullback.fst φ (yoneda.map (𝟙 Y)) ≫ ψ)
  exact ⟨a, (cancel_epi _).1 ha⟩

/-- On an empty space every value of a sheaf is terminal. -/
noncomputable def isTerminalOfIsEmpty {C : Type*} [Category C] {Z : TopCat.{u}} [IsEmpty Z]
    (F : Z.Sheaf C) (W : (Opens Z)ᵒᵖ) : IsTerminal (F.obj.obj W) := by
  have hW : W = op ⊥ := unop_injective (by ext x; exact isEmptyElim x)
  subst hW
  exact TopCat.Sheaf.isTerminalOfEmpty F

/-- Any two sheaves on an empty space are isomorphic. -/
noncomputable def sheafIsoOfIsEmpty {C : Type*} [Category C] {Z : TopCat.{u}} [IsEmpty Z]
    (F G : Z.Sheaf C) : F ≅ G :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun W => (isTerminalOfIsEmpty F W).uniqueUpToIso
      (isTerminalOfIsEmpty G W)) (fun _ => (isTerminalOfIsEmpty G _).hom_ext _ _))

/-- Degenerate case: over `U = ∅` (so `f⁻¹ U = ∅`) the naive Betti functor is a single point.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
theorem naiveBettiModuli_bot {X S : TopCat.{u}} (f : X ⟶ S) (n : ℕ) (Y : Scheme.{u}) :
    Nonempty (Unique (NaiveBettiModuli f n Y ⊥)) := by
  have : IsEmpty ((Opens.toTopCat X).obj ((Opens.map f).obj ⊥)) :=
    ⟨fun x => by obtain ⟨x, hx⟩ := x; exact Opens.mem_bot.mp hx⟩
  let F₀ : FreeLocalSystem (Y.presheaf.obj (op ⊤)) n
      ((Opens.toTopCat X).obj ((Opens.map f).obj ⊥)) :=
    ⟨(constantSheaf _ _).obj (ModuleCat.of _ (Y.presheaf.obj (op ⊤))),
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  refine ⟨⟨⟨Quotient.mk _ F₀⟩, fun q => Quotient.inductionOn q fun a => ?_⟩⟩
  exact Quotient.sound ⟨(ObjectProperty.fullyFaithfulι _).preimageIso
    (sheafIsoOfIsEmpty a.obj F₀.obj)⟩

/-- Degenerate case (the zero ring, `Y = ∅`): every stalk of every sheaf is free of rank `n`, so
every locally constant sheaf underlies a free local system of rank `n`.
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
theorem FreeLocalSystem.exists_obj_eq_of_subsingleton (R : CommRingCat.{u}) [Subsingleton R]
    (n : ℕ) {Z : TopCat.{u}} (F : Z.Sheaf (ModuleCat.{u} R)) (hF : F.IsLocallyConstant) :
    ∃ E : FreeLocalSystem R n Z, E.obj = F :=
  ⟨⟨F, hF, fun z =>
    have := Module.subsingleton R (F.presheaf.stalk z)
    ⟨LinearEquiv.ofSubsingleton _ _⟩⟩, rfl⟩

/-- Non-example: over a nonzero ring and a nonempty space, a sheaf is a free local system of at
most one rank (its stalks `R^n ≅ R^m` force `n = m`).
Catalogue: rt-def-naive-relative-betti-moduli-functor. -/
theorem FreeLocalSystem.rank_eq_of_obj_eq (R : CommRingCat.{u}) [Nontrivial R] {n m : ℕ}
    {Z : TopCat.{u}} [Nonempty Z] (E : FreeLocalSystem R n Z) (E' : FreeLocalSystem R m Z)
    (h : E.obj = E'.obj) : n = m := by
  obtain ⟨z⟩ := ‹Nonempty Z›
  obtain ⟨l⟩ := E.2.2 z
  obtain ⟨l'⟩ := E'.2.2 z
  rw [h] at l
  have := (l.symm.trans l').finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

end AlgebraicGeometry
