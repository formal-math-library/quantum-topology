import Canon.AlgebraicTopology.Quasicategory.Joyal
import Canon.Lemmas.FoundationalLemmas.Joyal.FreeInversion
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.FoundationalLemmas.Joyal.PartialOrder
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.CategoryTheory.Localization.Predicate

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial MonoidalClosed
  Opposite

namespace SSet

/-- A left inverse `g` of `f` is a retraction in the homotopy category: `[f] ≫ [g] = 1_x`.
Catches a witness for the opposite composite `f ∘ g = 1_y`.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
theorem Edge.LeftInvStruct.homMk_comp_homMk_inv {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y}
    (L : f.LeftInvStruct) :
    Truncated.HomotopyCategory.homMk f.toTruncated ≫
      Truncated.HomotopyCategory.homMk L.inv.toTruncated = 𝟙 _ := by
  rw [Truncated.HomotopyCategory.homMk_comp_homMk L.homInvId.toTruncated, Edge.toTruncated_id]
  exact Truncated.HomotopyCategory.homMk_id _

/-- An inverse (Mathlib's `InvStruct`) restricts to a left inverse with the same inverse edge
and the same witnessing 2-simplex `hom ≫ inv = 1_x`. Catches the opposite composite.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
theorem Edge.LeftInvStruct.exists_of_invStruct {X : SSet.{u}} {x y : X _⦋0⦌} {f : Edge x y}
    (I : f.InvStruct) :
    ∃ L : f.LeftInvStruct, L.inv = I.inv ∧ L.homInvId.simplex = I.homInvId.simplex :=
  ⟨⟨I.inv, I.homInvId⟩, rfl, rfl⟩

/-- Degenerate case: the identity edge of the vertex of `Δ⁰` is its own left inverse, witnessed
by the totally degenerate 2-simplex.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
def Edge.leftInvStructIdStdSimplexZero :
    (Edge.id ((stdSimplex.obj₀Equiv.{u} (n := 0)).symm 0)).LeftInvStruct :=
  ⟨Edge.id _, Edge.CompStruct.idCompId _⟩

/-- Model: in the nerve of the walking isomorphism (`coherentIso`, Cisinski's `J'`) the forward
edge `x₀ ⟶ x₁` has the backward edge as a left inverse, witnessed by the 2-simplex
`(hom, inv)` of composable arrows with long edge `1_{x₀}`, so left inverses exist for an edge
whose two ends differ.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
def Edge.leftInvStructCoherentIsoHom : coherentIso.hom.{u}.LeftInvStruct :=
  ⟨coherentIso.inv, coherentIso.homInvId⟩

/-- The model is genuine: the two ends `x₀, x₁` of the edge are distinct vertices.
Catalogue: ht-def-left-inverse-of-a-morphism. -/
theorem coherentIso_x₀_ne_x₁ : coherentIso.x₀.{u} ≠ coherentIso.x₁ := fun h ↦ by
  have := congrArg (fun z : coherentIso.{u} _⦋0⦌ ↦ z.obj 0) h
  exact Bool.false_ne_true (congrArg WalkingIso.equivBool this)

/-- In `X[f⁻¹]` the edge `f` has a left inverse: the 2-simplex `G` has `d₂ G = f` and degenerate
long edge `d₁ G`. Catches a collapsed triangle collapsing the wrong edge.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
theorem freeInversion_leftInverse {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ v : Δ[0] ⟶ freeInversion f,
      stdSimplex.δ 2 ≫ freeInversion.leftInvSimplex f =
        yonedaEquiv.symm f.edge ≫ freeInversion.ι f ∧
      stdSimplex.δ 1 ≫ freeInversion.leftInvSimplex f = stdSimplex.isTerminalObj₀.from _ ≫ v := by
  refine ⟨pushout.inr (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])
      (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ pushout.inl (stdSimplex.δ 2 ≫ collapsedTriangle.σ.{u})
      (stdSimplex.δ 0 ≫ collapsedTriangle.σ.{u}) ≫
      pushout.inr (yonedaEquiv.symm f.edge) freeInversionInterval.edge, ?_, ?_⟩
  · exact ((stdSimplex.δ 2 ≫= (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm).trans pushout.condition.symm
  · exact (Category.assoc _ _ _).symm.trans ((pushout.condition =≫ _).trans (Category.assoc _ _ _))

/-- In `X[f⁻¹]` the edge `f` has a right inverse: the 2-simplex `H` has `d₀ H = f` and degenerate
long edge `d₁ H`. Catches `J` glued so that it carries two left inverses and no right inverse
and a collapsed triangle collapsing the wrong edge.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
theorem freeInversion_rightInverse {X : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) :
    ∃ v : Δ[0] ⟶ freeInversion f,
      stdSimplex.δ 0 ≫ freeInversion.rightInvSimplex f =
        yonedaEquiv.symm f.edge ≫ freeInversion.ι f ∧
      stdSimplex.δ 1 ≫ freeInversion.rightInvSimplex f =
        stdSimplex.isTerminalObj₀.from _ ≫ v := by
  refine ⟨pushout.inr (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2])
      (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ pushout.inr (stdSimplex.δ 2 ≫ collapsedTriangle.σ.{u})
      (stdSimplex.δ 0 ≫ collapsedTriangle.σ.{u}) ≫
      pushout.inr (yonedaEquiv.symm f.edge) freeInversionInterval.edge, ?_, ?_⟩
  · have hJ := pushout.condition (f := stdSimplex.δ 2 ≫ collapsedTriangle.σ.{u})
      (g := stdSimplex.δ 0 ≫ collapsedTriangle.σ.{u}) =≫
        pushout.inr (yonedaEquiv.symm f.edge) freeInversionInterval.edge
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (hJ.symm.trans ((Category.assoc _ _ _ =≫ _).trans pushout.condition.symm)))
  · exact (Category.assoc _ _ _).symm.trans ((pushout.condition =≫ _).trans (Category.assoc _ _ _))

/-- Degenerate case: freely inverting the edge `0 ⟶ 1` of `Δ¹` gives `J = Δ¹[f⁻¹]`, with the
inclusion `Δ¹ ⟶ Δ¹[f⁻¹]` the edge of `J`. Catches `X[f⁻¹]` not glued to `J` along `f`.
Catalogue: ht-con-freely-inverting-a-morphism-in-a-simplicial-set. -/
theorem freeInversion_stdSimplex_one :
    ∃ e : freeInversion (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) ≅ freeInversionInterval.{u},
      freeInversion.ι _ ≫ e.hom = freeInversionInterval.edge := by
  have : IsIso (yonedaEquiv.symm (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).edge) := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]; infer_instance
  refine ⟨(asIso (pushout.inr (yonedaEquiv.symm (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).edge)
    freeInversionInterval.edge)).symm, ?_⟩
  have h1 : yonedaEquiv.symm (Edge.mk' (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).edge = 𝟙 _ := by
    rw [Edge.mk'_edge, Equiv.symm_apply_apply]
  exact (Iso.comp_inv_eq _).2
    ((Category.id_comp _).symm.trans ((h1 =≫ _).symm.trans pushout.condition))

/-- The empty simplicial set, the empty subcomplex of `Δ⁰`. -/
abbrev joyalEmptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

/-- The empty simplicial set has no vertex. -/
theorem emptySSet_not_hom (g : Δ[0] ⟶ joyalEmptySSet.{u}) : False := by
  have h := (yonedaEquiv g).2
  simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at h

/-- Every generator of an `I`-anodyne class has a vertex in its source, provided the
generators `S` do. -/
theorem anodyneGenerators_source_vertex {I : SSet.{u}} (i₀ i₁ : Δ[0] ⟶ I)
    {S : MorphismProperty SSet.{u}} (hS : ∀ ⦃A B : SSet.{u}⦄ (s : A ⟶ B), S s → Nonempty (Δ[0] ⟶ A))
    ⦃A B : SSet.{u}⦄ (s : A ⟶ B) (hs : anodyneGenerators i₀ i₁ S s) : Nonempty (Δ[0] ⟶ A) := by
  induction hs with
  | of s hs => exact hS s hs
  | end₀ n => exact ⟨lift (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const _ ⦋n⦌ 0)) ≫
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i₀ (boundary.{u} n).ι).inr⟩
  | end₁ n => exact ⟨lift (𝟙 _) (SSet.stdSimplex.map (SimplexCategory.const _ ⦋n⦌ 0)) ≫
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i₁ (boundary.{u} n).ι).inr⟩
  | cylinder s _ ih =>
    obtain ⟨v⟩ := ih
    exact ⟨lift coprod.inl (v ≫ s) ≫
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) (coprod.desc i₀ i₁) s).inr⟩

/-- The empty simplicial set is fibrant for the categorical anodyne extensions. -/
theorem rlp_categoricalAnodyneExtensions_emptySSet :
    categoricalAnodyneExtensions.rlp (terminal.from joyalEmptySSet.{u}) := by
  change (anodyneGenerators _ _ innerHornInclusions).rlp.llp.rlp _
  rw [MorphismProperty.rlp_llp_rlp]
  intro A B i hi
  obtain ⟨v⟩ := anodyneGenerators_source_vertex _ _ (fun _ _ s hs ↦ by
    cases hs with | intro i _ _ => exact ⟨yonedaEquiv.symm (horn.const _ i 0 _)⟩) i hi
  exact ⟨fun {f _} _ ↦ (emptySSet_not_hom (v ≫ f)).elim⟩

/-- If every generator in `S` has a vertex in its source, `∅` is fibrant for the
`I`-anodyne class, so `∅ ⟶ Δ⁰` is not `I`-anodyne. -/
theorem not_intervalAnodyneExtensions_bot_ι {I : SSet.{u}} (i₀ i₁ : Δ[0] ⟶ I)
    {S : MorphismProperty SSet.{u}}
    (hS : ∀ ⦃A B : SSet.{u}⦄ (s : A ⟶ B), S s → Nonempty (Δ[0] ⟶ A)) :
    ¬ intervalAnodyneExtensions i₀ i₁ S (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  intro h
  have hr : (anodyneGenerators i₀ i₁ S).rlp (terminal.from joyalEmptySSet.{u}) := by
    intro A B i hi
    obtain ⟨v⟩ := anodyneGenerators_source_vertex _ _ hS i hi
    exact ⟨fun {f _} _ ↦ (emptySSet_not_hom (v ≫ f)).elim⟩
  have := h _ hr
  exact emptySSet_not_hom (CommSq.lift (⟨terminal.hom_ext _ _⟩ : CommSq (𝟙 joyalEmptySSet.{u})
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (terminal.from _) (terminal.from _)))

/-- Every inner anodyne extension (Mathlib) is a categorical anodyne extension. Catches a class
generated without the inner horns.
Catalogue: ht-def-categorical-anodyne-extension. -/
theorem innerAnodyneExtensions_le_categoricalAnodyneExtensions :
    innerAnodyneExtensions.{u} ≤ categoricalAnodyneExtensions.{u} := by
  rw [innerAnodyneExtensions_eq_llp_rlp]
  exact MorphismProperty.antitone_llp
    (MorphismProperty.antitone_rlp fun _ _ f hf ↦ anodyneGenerators.of f hf)

/-- A simplicial set with the right lifting property against categorical anodyne extensions
is a quasi-category. Catches a class not containing the inner horns.
Catalogue: ht-def-categorical-anodyne-extension. -/
theorem quasicategory_of_rlp_categoricalAnodyneExtensions (X : SSet.{u})
    (hX : categoricalAnodyneExtensions.rlp (terminal.from X)) : X.Quasicategory :=
  (quasicategory_iff_innerFibration X).2 ⟨MorphismProperty.antitone_rlp
    (fun _ _ f hf ↦ MorphismProperty.le_llp_rlp _ _ (anodyneGenerators.of f hf)) _ hX⟩

/-- `J × K ∪ ∂J × L ⟶ J × L` is categorical anodyne for an inner horn `K ⟶ L`. Catches a
cylinder step whose `∂J ⟶ J` hits only one end.
Catalogue: ht-def-categorical-anodyne-extension. -/
theorem categoricalAnodyneExtensions_cylinder_horn {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i)
    (hn : i < Fin.last n) :
    categoricalAnodyneExtensions.{u} (Arrow.mk (coprod.desc
      (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge)) □ Arrow.mk (horn.{u} n i).ι).hom :=
  MorphismProperty.le_llp_rlp _ _
    (anodyneGenerators.cylinder _ (anodyneGenerators.of _ (horn_ι_mem_innerHornInclusions h0 hn)))

/-- `J × ∂Δⁿ ∪ {1} × Δⁿ ⟶ J × Δⁿ` is categorical anodyne. Catches a class with only the end `0`.
Catalogue: ht-def-categorical-anodyne-extension. -/
theorem categoricalAnodyneExtensions_end₁ (n : ℕ) :
    categoricalAnodyneExtensions.{u} (Arrow.mk (stdSimplex.δ 0 ≫ freeInversionInterval.edge) □
      Arrow.mk (boundary.{u} n).ι).hom :=
  MorphismProperty.le_llp_rlp _ _ (anodyneGenerators.end₁ n)

/-- Non-instance: `∅ ⟶ Δ⁰` is not categorical anodyne (`∅` is fibrant and has no vertex).
Catches a class containing all monomorphisms.
Catalogue: ht-def-categorical-anodyne-extension. -/
theorem not_categoricalAnodyneExtensions_bot_ι :
    ¬ categoricalAnodyneExtensions.{u} (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι :=
  not_intervalAnodyneExtensions_bot_ι _ _ fun _ _ s hs ↦ by
    cases hs with | intro i _ _ => exact ⟨yonedaEquiv.symm (horn.const _ i 0 _)⟩

/-- The right horn `Λ¹₁ ⟶ Δ¹` (not inner) belongs to `An^right_{J'}`. Catches a class generated
by the inner horns only.
Catalogue: ht-con-the-class-an-right-j-of-j-anodyne-extensions. -/
theorem coherentIsoRightAnodyneExtensions_horn_one_one :
    coherentIsoRightAnodyneExtensions.{u} Λ[1, 1].ι :=
  MorphismProperty.le_llp_rlp _ _ (anodyneGenerators.of _
    ((MorphismProperty.iSup_iff _ _).2 ⟨0, MorphismProperty.ofHoms.mk 0⟩))

/-- Every inner anodyne extension belongs to `An^right_{J'}`. Catches generators restricted to
`k = n` (the outer right horns only).
Catalogue: ht-con-the-class-an-right-j-of-j-anodyne-extensions. -/
theorem innerAnodyneExtensions_le_coherentIsoRightAnodyneExtensions :
    innerAnodyneExtensions.{u} ≤ coherentIsoRightAnodyneExtensions.{u} := by
  rw [innerAnodyneExtensions_eq_llp_rlp]
  refine MorphismProperty.antitone_llp (MorphismProperty.antitone_rlp ?_)
  rintro _ _ _ ⟨i, h0, -⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.pos_iff_ne_zero.1 h0)
  exact anodyneGenerators.of _
    ((MorphismProperty.iSup_iff _ _).2 ⟨_, MorphismProperty.ofHoms.mk k⟩)

/-- Non-instance: `∅ ⟶ Δ⁰` is not in `An^right_{J'}` (`∅` is fibrant: every right horn has a
vertex). Catches a class containing all monomorphisms.
Catalogue: ht-con-the-class-an-right-j-of-j-anodyne-extensions. -/
theorem not_coherentIsoRightAnodyneExtensions_bot_ι :
    ¬ coherentIsoRightAnodyneExtensions.{u} (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι :=
  not_intervalAnodyneExtensions_bot_ι _ _ fun _ _ s hs ↦ by
    obtain ⟨n, hn⟩ := (MorphismProperty.iSup_iff _ _).1 hs
    cases hn with | mk k => exact ⟨SSet.stdSimplex.map (SimplexCategory.const _ ⦋n⦌ 0) ≫
      horn.ι k.succ 0 (Fin.succ_ne_zero k).symm⟩

/-- The nondegenerate edge `0 ⟶ 1` of `Δ¹` is not invertible: it is not in the core
`k(Δ¹)`. -/
theorem stdSimplex_edge_not_mem_core :
    stdSimplex.edge.{u} 1 0 1 (by decide) ∉ (isoCore Δ[1]).obj (op ⦋1⦌) := by
  intro h
  obtain ⟨-, hI⟩ := h (𝟙 _)
  simp only [op_id, Functor.map_id_apply] at hI
  obtain ⟨I⟩ := hI
  have h0 : I.inv.edge 0 = 1 := congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) I.inv.src_eq
  have h1 : I.inv.edge 1 = 0 := congrArg (fun z : Δ[1] _⦋0⦌ ↦ z 0) I.inv.tgt_eq
  have hm : I.inv.edge 0 ≤ I.inv.edge 1 :=
    (stdSimplex.objEquiv I.inv.edge).toOrderHom.monotone (Fin.zero_le _)
  rw [h0, h1] at hm
  exact absurd hm (by decide)

/-- Non-instance: `Ob(Δ¹) ⟶ Δ¹` is not an isomorphism: through it the vertex swap of `Δ¹` would
extend to a map `Δ¹ ⟶ Δ¹` sending the edge `0 ⟶ 1` to an edge `1 ⟶ 0`. Catches `Ob(A)` taken
to be `A` itself.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
theorem not_isIso_objects_ι : ¬ IsIso (objects.ι (Δ[1] : SSet.{u})) := by
  intro _
  let s : (Δ[1] : SSet.{u}) _⦋0⦌ → (Δ[1] : SSet.{u}) _⦋0⦌ :=
    fun a ↦ stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv a).rev
  obtain ⟨φ, hφ⟩ : ∃ φ : (Δ[1] : SSet.{u}) ⟶ Δ[1], ∀ a, φ.app _ a = s a := by
    refine ⟨inv (objects.ι Δ[1]) ≫ Sigma.desc fun a ↦ yonedaEquiv.symm (s a), fun a ↦ ?_⟩
    have h : yonedaEquiv.symm a = Sigma.ι (fun _ : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (Δ[0] : SSet.{u})) a ≫
        objects.ι Δ[1] := (Sigma.ι_desc _ a).symm
    have key : yonedaEquiv.symm a ≫ inv (objects.ι Δ[1]) ≫
        Sigma.desc (fun a ↦ yonedaEquiv.symm (s a)) = yonedaEquiv.symm (s a) :=
      (h =≫ _).trans ((Category.assoc _ _ _).trans ((Sigma.ι _ a ≫=
        IsIso.hom_inv_id_assoc (objects.ι Δ[1]) _).trans (Sigma.ι_desc _ a)))
    have := congrArg yonedaEquiv key
    rwa [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have h0 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0)
    ((NatTrans.naturality_apply φ (SimplexCategory.δ 1).op (yonedaEquiv (𝟙 Δ[1]))).symm.trans
      (hφ _))
  have h1 := congrArg (fun z : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ z 0)
    ((NatTrans.naturality_apply φ (SimplexCategory.δ 0).op (yonedaEquiv (𝟙 Δ[1]))).symm.trans
      (hφ _))
  have hm := stdSimplex.monotone_apply (φ.app _ (yonedaEquiv (𝟙 Δ[1])))
    (show (0 : Fin 2) ≤ 1 by decide)
  change (φ.app _ (yonedaEquiv (𝟙 Δ[1]))) 0 = 1 at h0
  change (φ.app _ (yonedaEquiv (𝟙 Δ[1]))) 1 = 0 at h1
  change (φ.app _ (yonedaEquiv (𝟙 Δ[1]))) 0 ≤ (φ.app _ (yonedaEquiv (𝟙 Δ[1]))) 1 at hm
  rw [h0, h1] at hm
  exact absurd hm (by decide)

/-- Degenerate case: `k(Δ⁰, X) ≅ k(X)`. Catches `k(A, X)` pulled back along all of
`X^{Ob A}` instead of its core: then `k(Δ⁰, X) ≅ X`, and `X = Δ¹` is not its core.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
theorem functorCore_stdSimplex_zero (X : SSet.{u}) :
    Nonempty (functorCore Δ[0] X ≅ (isoCore X : SSet.{u})) := by
  let _ : Unique ((Δ[0] : SSet.{u}) _⦋0⦌) := ⟨⟨yonedaEquiv (𝟙 _)⟩,
    fun _ ↦ yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hT : IsTerminal (objects (Δ[0] : SSet.{u})) := stdSimplex.isTerminalObj₀.ofIso
    (coproductUniqueIso fun _ : (Δ[0] : SSet.{u}) _⦋0⦌ ↦ (Δ[0] : SSet.{u})).symm
  have : IsIso (objects.ι (Δ[0] : SSet.{u})) := isIso_of_isTerminal hT stdSimplex.isTerminalObj₀ _
  have : IsIso ((pre (objects.ι (Δ[0] : SSet.{u}))).app X) :=
    inferInstanceAs (IsIso ((internalHom.map (objects.ι (Δ[0] : SSet.{u})).op).app X))
  have := pullback_snd_iso_of_left_iso ((pre (objects.ι (Δ[0] : SSet.{u}))).app X)
    (isoCore ((ihom (objects (Δ[0] : SSet.{u}))).obj X)).ι
  exact ⟨@asIso _ _ _ _ _ this ≪≫ coreFunctor.mapIso
    (((internalHom.mapIso (hT.uniqueUpToIso isTerminalTensorUnit).op).app X).symm ≪≫
      (unitNatIso.app X).symm)⟩

/-- Characterisation: the restriction of a simplex of `k(A, X)` to `Ob(A)`, evaluated at a vertex
`b` of `Ob(A)`, lands in `k(X)` (natural transformations in `k(A, X)` are objectwise invertible).
Catches `k(A, X)` pulled back along all of `X^{Ob A}` instead of its core: then the statement,
as we formalise it, has a counterexample in Lean for `A = Δ⁰`, `X = Δ¹`.
Catalogue: ht-con-functor-infinity-category-k-a-x-with-objectwise-invertible-n. -/
theorem functorCore_eval_factors_core (A X : SSet.{u}) (b : Δ[0] ⟶ objects A) :
    ∃ ψ : functorCore A X ⟶ isoCore X, ψ ≫ (isoCore X).ι = pullback.fst _ _ ≫
      (pre (objects.ι A)).app X ≫ lift (stdSimplex.isTerminalObj₀.from _ ≫ b) (𝟙 _) ≫
        (ihom.ev (objects A)).app X := by
  have h : coreFunctor.map (lift (stdSimplex.isTerminalObj₀.from _ ≫ b) (𝟙 _) ≫
      (ihom.ev (objects A)).app X) ≫ (isoCore X).ι = (isoCore ((ihom (objects A)).obj X)).ι ≫
        lift (stdSimplex.isTerminalObj₀.from _ ≫ b) (𝟙 _) ≫ (ihom.ev (objects A)).app X := rfl
  exact ⟨pullback.snd _ _ ≫ coreFunctor.map (lift (stdSimplex.isTerminalObj₀.from _ ≫ b) (𝟙 _) ≫
      (ihom.ev (objects A)).app X), (Category.assoc _ _ _).trans ((pullback.snd _ _ ≫= h).trans
        ((Category.assoc _ _ _).symm.trans
          ((pullback.condition.symm =≫ _).trans (Category.assoc _ _ _))))⟩

/-- Non-instance: the vertex of `(Δ¹)^{Δ¹}` given by the identity of `Δ¹` is not in `h(Δ¹, Δ¹)`:
the identity does not send the edge `0 ⟶ 1` to an isomorphism. Catches `h(B, X)` without the
condition that maps factor through `k(X)`.
Catalogue: ht-con-simplicial-set-h-b-x-of-maps-sending-every-edge-of-b-to-an-i. -/
theorem id_not_mem_invertingFunctors :
    yonedaEquiv (curry (fst Δ[1] Δ[0])) ∉ (invertingFunctors.{u} Δ[1] Δ[1]).obj (op ⦋0⦌) := by
  intro h
  obtain ⟨φ, hφ⟩ := h (𝟙 _)
  rw [op_id, Functor.map_id_apply, Equiv.symm_apply_apply, uncurry_curry, lift_fst] at hφ
  apply stdSimplex_edge_not_mem_core
  have hs := (φ.app _ (stdSimplex.edge 1 0 1 (by decide))).2
  rwa [show ((φ.app _ (stdSimplex.edge 1 0 1 (by decide))) : Δ[1] _⦋1⦌) =
    stdSimplex.edge 1 0 1 (by decide) from
      congrArg (fun g ↦ g.app _ (stdSimplex.edge 1 0 1 (by decide))) hφ] at hs

/-- Every map `Δ⁰ ⟶ X` factors through the core `k(X)` (a vertex's only edge is its
identity). -/
theorem exists_comp_core_ι (X : SSet.{u}) (g : Δ[0] ⟶ X) :
    ∃ φ : Δ[0] ⟶ isoCore X, φ ≫ (isoCore X).ι = g := by
  refine ⟨Subcomplex.lift g ?_, Subcomplex.lift_ι _ _⟩
  rintro U _ ⟨w, rfl⟩ f
  refine ⟨trivial, ⟨(Edge.InvStruct.invStructId (g.app _ (yonedaEquiv (𝟙 Δ[0])))).ofEq ?_⟩⟩
  have h : (Δ[0] : SSet.{u}).map f.op w = (Δ[0] : SSet.{u}).σ 0 (yonedaEquiv (𝟙 Δ[0])) :=
    yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact (NatTrans.naturality_apply g _ _).symm.trans
    ((congrArg (g.app _) h.symm).trans (NatTrans.naturality_apply g f.op w))

/-- A functor `G : B ⟶ X` is an object of `h(B, X)` exactly when `G` carries every edge of `B`
to an invertible edge of `X`. -/
theorem mem_invertingFunctors_zero_iff {B X : SSet.{u}} (G : ((ihom B).obj X) _⦋0⦌) :
    G ∈ (invertingFunctors B X).obj (Opposite.op ⦋0⦌) ↔
      ∀ e : B _⦋1⦌, X.IsInvertibleEdge
        ((lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ uncurry (yonedaEquiv.symm G)).app _ e) := by
  constructor
  · intro h e
    obtain ⟨φ, hφ⟩ := h (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hφ
    rw [← hφ]
    have he := ((φ.app _ e).2 (𝟙 _)).2
    rw [op_id, Functor.map_id_apply] at he
    exact he
  · intro h v
    obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, Functor.map_id_apply]
    refine ⟨Subcomplex.lift
      (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ uncurry (yonedaEquiv.symm G)) ?_,
      Subcomplex.lift_ι _ _⟩
    rintro n _ ⟨σ, rfl⟩ f
    rw [← NatTrans.naturality_apply]
    exact ⟨trivial, h _⟩

/-- On a quasicategory the objects of `h(B, X)` are the functors inverting all edges in the sense
of `InfinityCat.invertingFunctors`. -/
theorem mem_invertingFunctors_zero_iff_univ {B X : SSet.{u}} [X.Quasicategory]
    (G : ((ihom B).obj X) _⦋0⦌) :
    G ∈ (invertingFunctors B X).obj (Opposite.op ⦋0⦌) ↔
      G ∈ InfinityCat.invertingFunctors Set.univ X :=
  (mem_invertingFunctors_zero_iff G).trans
    ⟨fun h e _ => (InfinityCat.invertsEdge_iff _ e).2 (h e),
      fun h e => (InfinityCat.invertsEdge_iff _ e).1 (h e trivial)⟩

/-- Degenerate case: `h(Δ⁰, X) = X^{Δ⁰}` (every map `Δ⁰ ⟶ X` inverts the only edge of
`Δ⁰`, its identity). Catches a condition excluding constant maps, such as factoring through a
subcomplex of `k(X)` missing vertices.
Catalogue: ht-con-simplicial-set-h-b-x-of-maps-sending-every-edge-of-b-to-an-i. -/
theorem invertingFunctors_stdSimplex_zero (X : SSet.{u}) : invertingFunctors Δ[0] X = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ ↦ exists_comp_core_ι X _

/-- `ev₁` evaluates at the vertex `1`: on the vertex of `h(Δ¹, X)` given by `u : Δ¹ ⟶ X` its
first component is the vertex `u(1)`. Catches evaluation at the vertex `0`.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
theorem invertingFunctors.ev₁_fst {X Y : SSet.{u}} (p : X ⟶ Y) (u : Δ[1] ⟶ X)
    (y : Δ[0] ⟶ (invertingFunctors Δ[1] X : SSet.{u}))
    (hy : y ≫ (invertingFunctors Δ[1] X).ι = curry (fst Δ[1] Δ[0] ≫ u)) :
    y ≫ invertingFunctors.ev₁ p ≫ pullback.fst _ _ = stdSimplex.δ 0 ≫ u := by
  rw [invertingFunctors.ev₁, pullback.lift_fst, reassoc_of% hy, ← Category.assoc, comp_lift,
    Category.comp_id, show lift (curry (fst Δ[1] Δ[0] ≫ u) ≫
      stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (curry (fst Δ[1] Δ[0] ≫ u)) =
      lift (curry (fst Δ[1] Δ[0] ≫ u) ≫ stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0) (𝟙 _) ≫
        (Δ[1] ◁ curry (fst Δ[1] Δ[0] ≫ u)) by rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, whiskerLeft_curry_ihom_ev_app, lift_fst_assoc, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]

/-- `h(B, p)` is composition with `p` on `X^B`. -/
@[reassoc]
theorem invertingFunctors.map_ι (B : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    invertingFunctors.map B p ≫ (invertingFunctors B Y).ι =
      (invertingFunctors B X).ι ≫ (ihom B).map p :=
  rfl

/-- `h(B, -)` preserves identities. Catches `h(B, p)` not induced by composition with `p`.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
theorem invertingFunctors.map_id (B X : SSet.{u}) :
    invertingFunctors.map B (𝟙 X) = 𝟙 _ := by
  rw [← cancel_mono (invertingFunctors B X).ι, invertingFunctors.map_ι,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]

/-- `h(B, -)` preserves composition. Catches `h(B, p)` not induced by composition with `p`.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
theorem invertingFunctors.map_comp (B : SSet.{u}) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    invertingFunctors.map B (p ≫ q) = invertingFunctors.map B p ≫ invertingFunctors.map B q := by
  rw [← cancel_mono (invertingFunctors B Z).ι, Category.assoc, invertingFunctors.map_ι,
    invertingFunctors.map_ι, invertingFunctors.map_ι_assoc, CategoryTheory.Functor.map_comp]

/-- The second component of `ev₁` is `h(Δ¹, p)`: on the vertex of `h(Δ¹, X)` given by
`u : Δ¹ ⟶ X` it is the vertex of `h(Δ¹, Y)` given by `u ≫ p`. Catches a second component that
forgets `p`.
Catalogue: ht-con-evaluation-at-1-map-ev-1-for-an-inner-fibration. -/
theorem invertingFunctors.ev₁_snd {X Y : SSet.{u}} (p : X ⟶ Y) (u : Δ[1] ⟶ X)
    (y : Δ[0] ⟶ (invertingFunctors Δ[1] X : SSet.{u}))
    (hy : y ≫ (invertingFunctors Δ[1] X).ι = curry (fst Δ[1] Δ[0] ≫ u)) :
    y ≫ invertingFunctors.ev₁ p ≫ pullback.snd _ _ ≫ (invertingFunctors Δ[1] Y).ι =
      curry (fst Δ[1] Δ[0] ≫ u ≫ p) := by
  rw [invertingFunctors.ev₁, pullback.lift_snd_assoc, invertingFunctors.map_ι, reassoc_of% hy,
    ← curry_natural_right, Category.assoc]

open modelCategoryJoyal in
/-- In the Joyal model structure the boundary inclusion `∂Δ¹ ⟶ Δ¹` is a cofibration. Catches
cofibrations taken to be the categorical anodyne extensions.
Catalogue: ht-def-joyal-model-structure. -/
theorem joyal_boundary_ι_cofibration :
    HomotopicalAlgebra.cofibrations SSet.{u} (boundary.{u} 1).ι :=
  (inferInstance : Mono (boundary.{u} 1).ι)

open modelCategoryJoyal in
/-- Every trivial fibration (lifting against all boundary inclusions) is a Joyal
fibration. Catches fibrations lifting against all weak equivalences, monomorphism dropped.
Catalogue: ht-def-joyal-model-structure. -/
theorem trivialFibrations_le_joyal_fibrations :
    SSet.trivialFibrations.{u} ≤ HomotopicalAlgebra.fibrations SSet.{u} :=
  MorphismProperty.antitone_rlp inf_le_left

/-- The two ends `0, 1 : Δ⁰ ⟶ J` of `J = Δ¹[f⁻¹]` are `J`-homotopic, witnessed by the projection
`J × Δ⁰ ⟶ J`. Catches `J`-homotopy replaced by the strict relation `f = g`.
Catalogue: ht-def-joyal-model-structure. -/
theorem freeInversionInterval.homotopic_ends :
    freeInversionInterval.Homotopic (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge) := by
  have h : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact ⟨fst _ _, by rw [lift_fst, h, Category.id_comp], by rw [lift_fst, h, Category.id_comp]⟩

/-- Non-instance: the vertices `0` and `1` of `Δ¹` are not `J`-homotopic: restricted to the
triangle `G` of `J`, a homotopy would give a 2-simplex of `Δ¹` with vertices `(0, 1, 0)`, which
is not monotone. Catches the total relation and `J` replaced by `Δ¹`.
Catalogue: ht-def-joyal-model-structure. -/
theorem freeInversionInterval.not_homotopic_stdSimplex_δ_one_δ_zero :
    ¬ freeInversionInterval.Homotopic (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (stdSimplex.δ 0) := by
  rintro ⟨h, h₀, h₁⟩
  let k : freeInversionInterval.{u} ⟶ Δ[1] :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ h
  have hk (e : Δ[0] ⟶ freeInversionInterval.{u}) :
      e ≫ k = lift (stdSimplex.isTerminalObj₀.from Δ[0] ≫ e) (𝟙 _) ≫ h := by
    rw [← Category.assoc, comp_lift, Category.comp_id, stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp,
      stdSimplex.isTerminalObj₀.hom_ext (e ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _)]
  obtain ⟨t, ht⟩ : ∃ t : ⦋2⦌ ⟶ ⦋1⦌, SSet.stdSimplex.map t = collapsedTriangle.σ.{u} ≫
      pushout.inl _ _ ≫ k := ⟨_, stdSimplex.map_preimage _⟩
  have hc : stdSimplex.δ 1 ≫ collapsedTriangle.σ.{u} =
      stdSimplex.isTerminalObj₀.from Δ[1] ≫ pushout.inr _ _ := pushout.condition
  have he (e : Δ[0] ⟶ Δ[1]) : e ≫ stdSimplex.δ 2 ≫ SSet.stdSimplex.map t =
      (e ≫ freeInversionInterval.edge) ≫ k := by
    rw [ht]
    rfl
  have v₀ : SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 ≫ t = SimplexCategory.δ 1 := by
    refine stdSimplex.map_injective ((stdSimplex.map_comp _ _).trans
      ((SSet.stdSimplex.map _ ≫= stdSimplex.map_comp _ _).trans ?_))
    change stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ SSet.stdSimplex.map t = stdSimplex.δ 1
    rw [he, hk, h₀]
  have v₁ : SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 ≫ t = SimplexCategory.δ 0 := by
    refine stdSimplex.map_injective ((stdSimplex.map_comp _ _).trans
      ((SSet.stdSimplex.map _ ≫= stdSimplex.map_comp _ _).trans ?_))
    change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ SSet.stdSimplex.map t = stdSimplex.δ 0
    rw [he, hk, h₁]
  have v₂ : SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 ≫ t =
      SimplexCategory.δ 1 ≫ SimplexCategory.δ 1 ≫ t := by
    refine stdSimplex.map_injective ((stdSimplex.map_comp _ _).trans
      ((SSet.stdSimplex.map _ ≫= stdSimplex.map_comp _ _).trans ?_))
    refine Eq.trans ?_ ((stdSimplex.map_comp _ _).trans
      (SSet.stdSimplex.map _ ≫= stdSimplex.map_comp _ _)).symm
    change stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ SSet.stdSimplex.map t =
      stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ SSet.stdSimplex.map t
    have key : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ collapsedTriangle.σ.{u} =
        stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ collapsedTriangle.σ := by
      rw [hc]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pushout.inr _ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (Category.assoc _ _ _))
    rw [ht, reassoc_of% key]
  replace v₀ := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) v₀
  replace v₁ := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) v₁
  replace v₂ := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) v₂
  have hm := t.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  change t.toOrderHom 0 = 0 at v₀
  change t.toOrderHom 1 = 1 at v₁
  change t.toOrderHom 2 = t.toOrderHom 0 at v₂
  rw [v₂, v₀, v₁] at hm
  exact absurd hm (by decide)

/-- Degenerate case: identities are weak categorical equivalences.
Catalogue: ht-def-joyal-model-structure. -/
theorem weakCategoricalEquivalences_id (A : SSet.{u}) :
    modelCategoryJoyal.weakCategoricalEquivalences (𝟙 A) := fun _ _ ↦
  ⟨fun a ↦ ⟨a, by simpa only [Category.id_comp] using Relation.EqvGen.refl a⟩,
    fun b b' h ↦ by simpa only [Category.id_comp] using h⟩

/-- Non-instance: `∅ ⟶ Δ⁰` is not a weak categorical equivalence (the fibrant `∅` receives a map
from `∅` but none from `Δ⁰`). Catches test objects `X` required to be trivially fibrant
(right lifting against all monomorphisms) instead of fibrant.
Catalogue: ht-def-joyal-model-structure. -/
theorem not_weakCategoricalEquivalences_emptySSet :
    ¬ modelCategoryJoyal.weakCategoricalEquivalences (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι := by
  intro h
  obtain ⟨b, -⟩ := (h _ rlp_categoricalAnodyneExtensions_emptySSet).1 (𝟙 _)
  exact emptySSet_not_hom b

/-- The swap `Y ⊗ Z ⟶ Z ⊗ Y` is natural in `Z` (left whiskering). -/
theorem lift_snd_fst_whiskerLeft {Y Z Z' : SSet.{u}} (k : Z ⟶ Z') :
    Y ◁ k ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ k ▷ Y := by
  ext1 <;> simp only [comp_lift, whiskerLeft_snd, whiskerLeft_fst, lift_fst, lift_snd,
    lift_whiskerRight]

/-- The swap `Z ⊗ Y ⟶ Y ⊗ Z` is natural in `Z` (right whiskering). -/
theorem lift_snd_fst_whiskerRight {Y Z Z' : SSet.{u}} (k : Z ⟶ Z') :
    k ▷ Y ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ Y ◁ k := by
  ext1 <;> simp only [comp_lift, whiskerRight_snd, whiskerRight_fst, lift_fst, lift_snd,
    lift_whiskerLeft]

/-- The swap is an involution. -/
theorem lift_snd_fst_comp_lift_snd_fst {Y Z : SSet.{u}} :
    (lift (snd _ _) (fst _ _) : Y ⊗ Z ⟶ Z ⊗ Y) ≫ lift (snd _ _) (fst _ _) = 𝟙 _ := by
  ext1 <;> simp only [comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]

/-- Maps out of `(Δ⁰ ⨿ Δ⁰) ⊗ Y` agree if they agree on both copies of `Δ⁰ ⊗ Y`. -/
theorem coprod_tensor_hom_ext {Y X : SSet.{u}} {f g : (Δ[0] ⨿ Δ[0] : SSet.{u}) ⊗ Y ⟶ X}
    (hl : coprod.inl ▷ Y ≫ f = coprod.inl ▷ Y ≫ g)
    (hr : coprod.inr ▷ Y ≫ f = coprod.inr ▷ Y ≫ g) : f = g := by
  have key : curry (lift (snd _ _) (fst _ _) ≫ f) = curry (lift (snd _ _) (fst _ _) ≫ g) := by
    apply coprod.hom_ext
    · rw [← curry_natural_left, ← curry_natural_left, reassoc_of% lift_snd_fst_whiskerLeft, hl,
        ← reassoc_of% lift_snd_fst_whiskerLeft]
    · rw [← curry_natural_left, ← curry_natural_left, reassoc_of% lift_snd_fst_whiskerLeft, hr,
        ← reassoc_of% lift_snd_fst_whiskerLeft]
  simpa only [reassoc_of% lift_snd_fst_comp_lift_snd_fst] using
    lift (snd _ _) (fst _ _) ≫= curry_injective key

/-- A map out of `(Δ⁰ ⨿ Δ⁰) ⊗ Y` with prescribed restrictions to both copies. -/
theorem exists_coprod_tensor_desc {Y X : SSet.{u}} (f g : (Δ[0] : SSet.{u}) ⊗ Y ⟶ X) :
    ∃ G : (Δ[0] ⨿ Δ[0] : SSet.{u}) ⊗ Y ⟶ X, coprod.inl ▷ Y ≫ G = f ∧ coprod.inr ▷ Y ≫ G = g := by
  refine ⟨lift (snd _ _) (fst _ _) ≫ uncurry (coprod.desc (curry (lift (snd _ _) (fst _ _) ≫ f))
    (curry (lift (snd _ _) (fst _ _) ≫ g))), ?_, ?_⟩
  · rw [reassoc_of% lift_snd_fst_whiskerRight, ← uncurry_natural_left, coprod.inl_desc,
      uncurry_curry, reassoc_of% lift_snd_fst_comp_lift_snd_fst]
  · rw [reassoc_of% lift_snd_fst_whiskerRight, ← uncurry_natural_left, coprod.inr_desc,
      uncurry_curry, reassoc_of% lift_snd_fst_comp_lift_snd_fst]

/-- For `X` fibrant (lifting against categorical anodyne maps) and `s : A ⟶ B` whose
`J`-cylinder `J × A ∪ ∂J × B ⟶ J × B` is categorical anodyne, a `J`-homotopy `s ≫ b ~ s ≫ b'`
extends to a `J`-homotopy `b ~ b'`. -/
theorem freeInversionInterval.homotopic_of_cylinder {X A B : SSet.{u}}
    (hX : categoricalAnodyneExtensions.rlp (terminal.from X)) (s : A ⟶ B)
    (hs : categoricalAnodyneExtensions.{u} (Arrow.mk (coprod.desc
      (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge)) □ Arrow.mk s).hom)
    {b b' : B ⟶ X} (h : freeInversionInterval.Homotopic (s ≫ b) (s ≫ b')) :
    freeInversionInterval.Homotopic b b' := by
  obtain ⟨H, h₀, h₁⟩ := h
  obtain ⟨G, hG₀, hG₁⟩ := exists_coprod_tensor_desc (snd _ _ ≫ b) (snd _ _ ≫ b')
  have w : coprod.desc (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
      (stdSimplex.δ 0 ≫ freeInversionInterval.edge) ▷ A ≫ H = _ ◁ s ≫ G := by
    refine coprod_tensor_hom_ext ?_ ?_
    · rw [← comp_whiskerRight_assoc, coprod.inl_desc, ← whisker_exchange_assoc, hG₀,
        whiskerLeft_snd_assoc, ← h₀, ← Category.assoc]
      congr 1
      ext1
      · rw [whiskerRight_fst, Category.assoc, lift_fst]
        exact ((stdSimplex.isTerminalObj₀.hom_ext
          (snd _ _ ≫ stdSimplex.isTerminalObj₀.from A) (fst _ _) =≫ _).symm.trans
            (Category.assoc _ _ _))
      · simp only [comp_whiskerRight, Category.assoc, whiskerRight_snd, comp_lift,
          Category.comp_id, lift_snd]
    · rw [← comp_whiskerRight_assoc, coprod.inr_desc, ← whisker_exchange_assoc, hG₁,
        whiskerLeft_snd_assoc, ← h₁, ← Category.assoc]
      congr 1
      ext1
      · rw [whiskerRight_fst, Category.assoc, lift_fst]
        exact ((stdSimplex.isTerminalObj₀.hom_ext
          (snd _ _ ≫ stdSimplex.isTerminalObj₀.from A) (fst _ _) =≫ _).symm.trans
            (Category.assoc _ _ _))
      · simp only [comp_whiskerRight, Category.assoc, whiskerRight_snd, comp_lift,
          Category.comp_id, lift_snd]
  obtain ⟨⟨L⟩⟩ := (hX _ hs).sq_hasLift (⟨terminal.hom_ext _ _⟩ : CommSq (pushout.desc H G w)
    (Arrow.mk _ □ Arrow.mk s).hom (terminal.from X) (terminal.from _))
  obtain ⟨K, hr⟩ : ∃ K : freeInversionInterval.{u} ⊗ B ⟶ X,
      coprod.desc (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
        (stdSimplex.δ 0 ≫ freeInversionInterval.edge) ▷ B ≫ K = G := by
    refine ⟨L.l, ?_⟩
    have := pushout.inr _ _ ≫= L.fac_left
    rw [pushout.inr_desc] at this
    refine Eq.trans ?_ this
    exact (((Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) _ s).inr_ι).symm =≫
      L.l).trans (Category.assoc _ _ _)
  refine ⟨K, ?_, ?_⟩
  · have e : lift (stdSimplex.isTerminalObj₀.from B ≫ stdSimplex.δ 1 ≫ freeInversionInterval.edge)
        (𝟙 B) = lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ coprod.inl ▷ B ≫
          coprod.desc (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
            (stdSimplex.δ 0 ≫ freeInversionInterval.edge) ▷ B := by
      ext1
      · simpa only [lift_fst, lift_whiskerRight_assoc, lift_whiskerRight, Category.assoc] using
          stdSimplex.isTerminalObj₀.from B ≫= (coprod.inl_desc _ _).symm
      · simp only [lift_snd, lift_whiskerRight_assoc, lift_whiskerRight, Category.assoc]
    calc _ = _ := e =≫ K
      _ = lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ coprod.inl ▷ B ≫ G := by
        simp only [Category.assoc, hr]
      _ = b := by rw [hG₀, lift_snd_assoc, Category.id_comp]
  · have e : lift (stdSimplex.isTerminalObj₀.from B ≫ stdSimplex.δ 0 ≫ freeInversionInterval.edge)
        (𝟙 B) = lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ coprod.inr ▷ B ≫
          coprod.desc (stdSimplex.δ 1 ≫ freeInversionInterval.edge.{u})
            (stdSimplex.δ 0 ≫ freeInversionInterval.edge) ▷ B := by
      ext1
      · simpa only [lift_fst, lift_whiskerRight_assoc, lift_whiskerRight, Category.assoc] using
          stdSimplex.isTerminalObj₀.from B ≫= (coprod.inr_desc _ _).symm
      · simp only [lift_snd, lift_whiskerRight_assoc, lift_whiskerRight, Category.assoc]
    calc _ = _ := e =≫ K
      _ = lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ coprod.inr ▷ B ≫ G := by
        simp only [Category.assoc, hr]
      _ = b' := by rw [hG₁, lift_snd_assoc, Category.id_comp]

/-- The inner horn inclusion `Λ²₁ ⟶ Δ²` is a weak categorical equivalence (Cisinski,
Theorem 2.4.19): for fibrant `X`, maps `Λ²₁ ⟶ X` extend along it, and by lifting against the
`J`-cylinder on `Λ²₁ ⟶ Δ²`, `J`-homotopies of restrictions extend. Catches weak equivalences tested against every
`X`, fibrancy dropped.
Catalogue: ht-def-joyal-model-structure. -/
theorem weakCategoricalEquivalences_horn_two_one :
    modelCategoryJoyal.weakCategoricalEquivalences (horn.{u} 2 1).ι := by
  intro X hX
  have hι : categoricalAnodyneExtensions.{u} (horn.{u} 2 1).ι := MorphismProperty.le_llp_rlp _ _
    (anodyneGenerators.of _ (horn_ι_mem_innerHornInclusions (by decide) (by decide)))
  have ext (a : (Λ[2, 1] : SSet.{u}) ⟶ X) : ∃ b : Δ[2] ⟶ X, (horn.{u} 2 1).ι ≫ b = a := by
    obtain ⟨⟨L⟩⟩ := (hX _ hι).sq_hasLift (⟨terminal.hom_ext _ _⟩ :
      CommSq a (horn.{u} 2 1).ι (terminal.from X) (terminal.from _))
    exact ⟨L.l, L.fac_left⟩
  have hcyl := categoricalAnodyneExtensions_cylinder_horn.{u} (n := 2) (i := 1) (by decide)
    (by decide)
  have key (c c' : (Λ[2, 1] : SSet.{u}) ⟶ X)
      (h : Relation.EqvGen freeInversionInterval.Homotopic c c') :
      ∀ b b' : Δ[2] ⟶ X, (horn.{u} 2 1).ι ≫ b = c → (horn.{u} 2 1).ι ≫ b' = c' →
        Relation.EqvGen freeInversionInterval.Homotopic b b' := by
    induction h with
    | rel c c' hc =>
      rintro b b' rfl rfl
      exact .rel _ _ (freeInversionInterval.homotopic_of_cylinder hX _ hcyl hc)
    | refl c =>
      rintro b b' rfl hb
      refine .rel _ _ (freeInversionInterval.homotopic_of_cylinder hX _ hcyl
        ⟨snd _ _ ≫ (horn.{u} 2 1).ι ≫ b, ?_, ?_⟩)
      · rw [lift_snd_assoc, Category.id_comp]
      · rw [lift_snd_assoc, Category.id_comp, hb]
    | symm c c' _ ih =>
      intro b b' hb hb'
      exact .symm _ _ (ih b' b hb' hb)
    | trans c c' c'' _ _ ih₁ ih₂ =>
      intro b b'' hb hb''
      obtain ⟨b', hb'⟩ := ext c'
      exact .trans _ _ _ (ih₁ b b' hb hb') (ih₂ b' b'' hb' hb'')
  refine ⟨fun a ↦ ?_, fun b b' h ↦ key _ _ h b b' rfl rfl⟩
  obtain ⟨b, rfl⟩ := ext a
  exact ⟨b, .refl _⟩

/-- `X[f⁻¹]` is free on the two inverse triangles, which are independent of one another. -/
example {X Y : SSet.{u}} {x y : X _⦋0⦌} (f : Edge x y) (φ : X ⟶ Y) (G H : Δ[2] ⟶ Y)
    (p q : Δ[0] ⟶ Y) (hG : stdSimplex.δ 2 ≫ G = yonedaEquiv.symm f.edge ≫ φ)
    (hG' : stdSimplex.δ 1 ≫ G = stdSimplex.isTerminalObj₀.from _ ≫ p)
    (hH : stdSimplex.δ 0 ≫ H = yonedaEquiv.symm f.edge ≫ φ)
    (hH' : stdSimplex.δ 1 ≫ H = stdSimplex.isTerminalObj₀.from _ ≫ q) :
    ∃! ψ : freeInversion f ⟶ Y, freeInversion.ι f ≫ ψ = φ ∧
      freeInversion.leftInvSimplex f ≫ ψ = G ∧ freeInversion.rightInvSimplex f ≫ ψ = H :=
  FoundationalLemmas.Joyal.existsUnique_desc_freeInversion f φ G H p q hG hG' hH hH'

/-- The nerve of a partial order is fibrant: `X ⟶ Δ⁰` lifts against the categorical anodyne
extensions. -/
example {P : Type u} [PartialOrder P] :
    categoricalAnodyneExtensions.rlp (terminal.from (nerve P)) :=
  FoundationalLemmas.Joyal.rlp_categoricalAnodyneExtensions_nerve

/-- The weak homotopy equivalence `Δ¹ ⟶ Δ⁰` is not a weak categorical equivalence. -/
example : ¬ modelCategoryJoyal.weakCategoricalEquivalences
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) :=
  FoundationalLemmas.Joyal.not_weakCategoricalEquivalences_stdSimplex_one_toPoint

/-- The fold map of a point is not a weak categorical equivalence: surjectivity on homotopy
classes fails. -/
example : ¬ modelCategoryJoyal.weakCategoricalEquivalences
    (coprod.desc (𝟙 _) (𝟙 _) : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[0]) :=
  FoundationalLemmas.Joyal.not_weakCategoricalEquivalences_fold

/-- A point in two points is not a weak categorical equivalence: injectivity on homotopy classes
fails. -/
example : ¬ modelCategoryJoyal.weakCategoricalEquivalences
    (coprod.inl : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⨿ Δ[0]) :=
  FoundationalLemmas.Joyal.not_weakCategoricalEquivalences_inl

open SSet.modelCategoryJoyal in
/-- The fibrations between quasicategories are the isofibrations. -/
theorem modelCategoryJoyal.fibrations_iff {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    (q : X ⟶ Y) : HomotopicalAlgebra.fibrations SSet.{u} q ↔ IsIsofibration q :=
  FoundationalLemmas.Joyal.fibrations_iff_isIsofibration q

open modelCategoryJoyal in
/-- Cofibrations are only the monomorphisms: collapsing `Δ¹` to a point is none. -/
theorem modelCategoryJoyal.not_cofibration_collapse :
    ¬ HomotopicalAlgebra.cofibrations SSet.{u} (stdSimplex.isTerminalObj₀.from Δ[1]) := by
  intro (h : Mono _)
  have e : (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = stdSimplex.δ 1 :=
    (cancel_mono (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))).1
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact absurd (congrArg (fun φ => stdSimplex.obj₀Equiv (yonedaEquiv φ)) e) (by decide)

open modelCategoryJoyal in
/-- One end of the free-living isomorphism is an inner fibration over it and no fibration: the
isomorphism out of that end has no lift. -/
theorem modelCategoryJoyal.not_fibration_coherentIso_x₀ :
    innerFibrations (const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) ∧
      ¬ HomotopicalAlgebra.fibrations SSet.{u}
        (const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u}) := by
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨MorphismProperty.of_isIso innerFibrations _⟩
  refine ⟨(InfinityCat.innerFibration_of_quasicategory_nerve _).mem, fun h => ?_⟩
  obtain ⟨e, -, he, -⟩ := ((modelCategoryJoyal.fibrations_iff _).1 h).2
    (stdSimplex.obj₀Equiv.symm 0) coherentIso.hom.edge
    (coherentIso.hom.src_eq.trans (const_app_vertex _ _).symm) ⟨coherentIso.invStructHom.ofEq rfl⟩
  refine coherentIso_x₀_ne_x₁ ?_
  refine (const_app_vertex coherentIso.x₀ ((Δ[0] : SSet.{u}).δ 0 e)).symm.trans ?_
  exact (NatTrans.naturality_apply (const coherentIso.x₀ : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u})
    (SimplexCategory.δ (0 : Fin 2)).op e).trans
    ((congrArg (coherentIso.{u}.δ 0) he).trans coherentIso.hom.tgt_eq)

/-- The end `0` of the interval `J` is itself a categorical anodyne extension. -/
theorem categoricalAnodyneExtensions_zeroEnd :
    categoricalAnodyneExtensions.{u} (stdSimplex.δ 1 ≫ freeInversionInterval.edge) := by
  intro E B p hp
  refine ⟨fun {f g} sq => ?_⟩
  let S := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (stdSimplex.δ 1 ≫ freeInversionInterval.edge) (boundary.{u} 0).ι
  have : ∀ k, IsEmpty ((boundary.{u} 0 : SSet.{u}).obj k) := by
    intro k; rw [boundary_zero]; exact ⟨fun z => z.2⟩
  have hinit {K Z : SSet.{u}} (a b : K ⊗ (boundary.{u} 0 : SSet.{u}) ⟶ Z) : a = b := by
    have : ∀ k, IsEmpty ((K ⊗ (boundary.{u} 0 : SSet.{u})).obj k) := fun k =>
      ⟨fun z => (this k).false ((snd K _).app _ z)⟩
    ext k z; exact ((this k).false z).elim
  let e : freeInversionInterval.{u} ⊗ (boundary.{u} 0 : SSet.{u}) ⟶ E :=
    snd _ _ ≫ { app := fun k => TypeCat.ofHom fun z => ((this k).false z).elim
                naturality := fun k _ _ => by ext z; exact ((this k).false z).elim }
  let a : S.pt ⟶ E := S.isPushout.desc e (fst _ _ ≫ f) (hinit _ _)
  have ha : S.inr ≫ a = fst _ _ ≫ f := S.isPushout.inr_desc _ _ _
  have hsq : CommSq a S.ι p (fst _ _ ≫ g) := ⟨S.hom_ext (hinit _ _)
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ha)).trans
      ((Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·) sq.w).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g) (whiskerRight_fst _ _).symm)).trans
            ((Category.assoc _ _ _).trans (S.inr_ι_assoc _).symm)))))⟩
  have : HasLiftingProperty S.ι p := hp _ (anodyneGenerators.end₀ 0)
  have hend : (stdSimplex.δ 1 ≫ freeInversionInterval.edge) ≫
      lift (𝟙 freeInversionInterval.{u}) (stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 _) (𝟙 _) ≫ S.inr ≫ S.ι := by
    rw [S.inr_ι]
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨⟨⟨lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ hsq.lift, ?_, ?_⟩⟩⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hsq.lift) hend).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (S.inr ≫ ·) hsq.fac_left).trans ha))).trans ?_)
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp f)
  · exact (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hsq.fac_right).trans
      ((lift_fst_assoc _ _ _).trans (Category.id_comp g)))

end SSet

namespace CategoryTheory.MorphismProperty

/-- If `C` is a groupoid, the groupoidification functor `C ⥤ π₁(C)` is an equivalence.
Also true of the localisation at any class of isomorphisms (`⊥` included), so it catches only
a quotient that is not a localisation.
Catalogue: ht-def-localization-of-a-category-groupoidification. -/
theorem localization_top_Q_isEquivalence (C : Type*) [Groupoid C] :
    (MorphismProperty.Q (⊤ : MorphismProperty C)).IsEquivalence := by
  have : (𝟭 C).IsLocalization ⊤ :=
    Functor.IsLocalization.for_id _ fun _ _ f _ ↦ (inferInstance : IsIso f)
  exact Functor.isEquivalence_of_iso (Localization.compUniqFunctor (𝟭 C) (MorphismProperty.Q ⊤) ⊤)

/-- `π₁(C)` inverts every morphism of an arbitrary category `C`. Catches the localisation at a
smaller class, e.g. `⊥` (for the poset `Fin 2`, `Q ⊥` is an equivalence and `0 ⟶ 1` is not
invertible).
Catalogue: ht-def-localization-of-a-category-groupoidification. -/
theorem localization_top_Q_map_isIso (C : Type*) [Category C] {a b : C} (f : a ⟶ b) :
    IsIso ((MorphismProperty.Q (⊤ : MorphismProperty C)).map f) :=
  Localization.inverts _ ⊤ f trivial

end CategoryTheory.MorphismProperty
