import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.BijectiveEdges
import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.Crossing
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Boundary
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve
import Canon.Lemmas.InfinityCat.SingularKan

/-!
# Little cubes over one pointed finite set

The morphisms of little cubes whose map of pointed sets is an identity form a contractible space:
each cube grows to the whole cube.  So a boundary of a simplex in the part of the infinity-operad
of little cubes over one pointed finite set is filled there, and this part is weakly
contractible.

## Main definitions

* `InfinityCat.CubeFam.IsIdentityIndex`
* `InfinityCat.LittleCubesOperad.objectPart n m`: the part over `⟨m⟩`.

## Main results

* `InfinityCat.LittleCubesOperad.rlp_objectPart`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory Limits HomotopicalAlgebra
open CategoryTheory.SimplicialNerve.HornFilling (pt Chain Avoids)
open Canon (singularIn)

noncomputable section

namespace Canon.singularIn

variable {X : TopCat.{0}} (S : Set X)

/-- The inclusion of a part of a space. -/
abbrev inclusion : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular simplices in a part are those of the part. -/
theorem eq_range : singularIn S = Subcomplex.range (TopCat.toSSet.map (inclusion S)) := by
  refine Subfunctor.ext (funext fun L ↦ Set.ext fun σ ↦ ⟨fun h ↦ ?_, ?_⟩)
  · refine ⟨((TopCat.of S).toSSetObjEquiv L).symm ⟨fun z ↦ ⟨X.toSSetObjEquiv L σ z, h z⟩,
      (X.toSSetObjEquiv L σ).continuous.subtype_mk _⟩, (X.toSSetObjEquiv L).injective ?_⟩
    exact ContinuousMap.ext fun z ↦ rfl
  · rintro ⟨τ, rfl⟩ z
    exact ((TopCat.of S).toSSetObjEquiv L τ z).2

/-- The singular simplices in a contractible part extend along monomorphisms. -/
theorem rlp_terminal_from [ContractibleSpace S] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (terminal.from (singularIn S : SSet.{0})) := by
  have hc : IsContractibleSSet (singularIn S : SSet.{0}) := isContractible
  have hpt := Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ Limits.terminalIsTerminal
    (terminal.from (Δ[0] : SSet.{0}))
  have hw : IsWeakEquivalence (terminal.from (singularIn S : SSet.{0})) := by
    have h := IsWeakEquivalence.comp hc (IsWeakEquivalence.of_isIso (terminal.from (Δ[0] : SSet.{0})))
    rwa [terminal.comp_from] at h
  have : SSet.KanComplex (⊤_ SSet.{0}) :=
    SSet.KanComplex.iff.2 fun _ _ _ _ ↦
      ⟨terminal.from _, fun _ _ ↦ terminal.hom_ext _ _⟩
  rw [eq_range] at hw ⊢
  have : Mono (inclusion S) := (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Mono (TopCat.toSSet.map (inclusion S)) := TopCat.toSSet.map_mono (inclusion S)
  let r := Subfunctor.toRange (TopCat.toSSet.map (inclusion S))
  have : IsIso r := inferInstanceAs (IsIso (Subfunctor.toRange (TopCat.toSSet.map (inclusion S))))
  have h := (IsWeakEquivalence.of_isIso r).comp hw
  rw [terminal.comp_from] at h
  let re := asIso r
  refine ((MorphismProperty.monomorphisms SSet.{0}).rlp.arrow_mk_iso_iff
    (Arrow.isoMk (f := Arrow.mk (terminal.from (TopCat.toSSet.obj (TopCat.of S))))
      (g := Arrow.mk (terminal.from _)) re (Iso.refl _) (terminal.hom_ext _ _))).1 ?_
  exact IsWeakEquivalence.rlp_of_fibration (p := terminal.from _) h

end Canon.singularIn

namespace InfinityCat

variable {n : ℕ}

/-- The segments to the identity depend continuously on the embedding and the time. -/
theorem RectEmb.continuous_uncurry_toIdentity :
    Continuous fun p : RectEmb n × unitInterval => p.1.toIdentity p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
    (continuous_pi fun i => ?_)) _
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply i).comp (RectEmb.continuous_scale.comp continuous_fst))).add
        (continuous_subtype_val.comp continuous_snd)
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply i).comp (RectEmb.continuous_shift.comp continuous_fst))

namespace CubeFam

/-- A morphism sends every cube into the cube with the same number. -/
def IsIdentityIndex {a b : ℕ} (f : Hom n a b) : Prop :=
  ∀ i, (Hom.index f i).map Fin.val = some i.val

theorem isIdentityIndex_comp {a b c : ℕ} {f : Hom n a b} {g : Hom n b c}
    (hf : IsIdentityIndex f) (hg : IsIdentityIndex g) : IsIdentityIndex (f.comp g) := fun i ↦ by
  have h : Hom.index (f.comp g) i = (Hom.index f i).bind (Hom.index g) :=
    Slot.index_comp g.1 (f.1 i)
  obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.1 (hf i)
  rw [h, hj, Option.bind_some, hg j, hij]

/-- A morphism with the identity as map of pointed sets. -/
theorem isIdentityIndex_of_index {m : ℕ} {f : Hom n m m} (h : Hom.index f = some) :
    IsIdentityIndex f := fun i ↦ by
  rw [congrFun h i]
  rfl

/-- The rectilinear embedding of a slot. -/
def slotEmb {b : ℕ} : Slot n b → RectEmb n :=
  Sum.elim (fun _ ↦ RectEmb.id n) fun s ↦ s.2

theorem continuous_slotEmb {b : ℕ} : Continuous (slotEmb : Slot n b → RectEmb n) :=
  continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ ↦ continuous_id⟩

theorem slot_eq_of_isIdentityIndex {m : ℕ} {f : Hom n m m} (h : IsIdentityIndex f) (i : Fin m) :
    f.1 i = Sum.inr ⟨i, slotEmb (f.1 i)⟩ := by
  obtain ⟨j, hj, hij⟩ := Option.map_eq_some_iff.1 (h i)
  obtain rfl : j = i := Fin.ext hij
  rcases hs : f.1 j with u | ⟨k, c⟩
  · exact absurd ((congrArg Slot.index hs).symm.trans hj) (by simp [Slot.index])
  · obtain rfl : k = j :=
      Option.some_injective _ ((congrArg Slot.index hs).symm.trans hj)
    rfl

/-- Cubes with their own numbers. -/
def ownCubes {m : ℕ} (c : Fin m → RectEmb n) : Hom n m m :=
  ⟨fun i ↦ Sum.inr ⟨i, c i⟩, fun _ _ _ _ _ hne h h' ↦ absurd
    ((Sigma.mk.inj (Sum.inr.inj h)).1.trans (Sigma.mk.inj (Sum.inr.inj h')).1.symm) hne⟩

theorem isIdentityIndex_ownCubes {m : ℕ} (c : Fin m → RectEmb n) :
    IsIdentityIndex (ownCubes c) :=
  fun _ ↦ rfl

/-- The embedding of one cube depends continuously on the morphism. -/
theorem continuous_slotEmb_apply {a b : ℕ} (i : Fin a) :
    Continuous fun f : Hom n a b ↦ slotEmb (f.1 i) :=
  continuous_slotEmb.comp ((continuous_apply i).comp continuous_subtype_val)

/-- The morphisms over an identity form a contractible space. -/
theorem contractibleSpace_isIdentityIndex (m : ℕ) :
    ContractibleSpace {f : Hom n m m // IsIdentityIndex f} := by
  rw [contractible_iff_id_nullhomotopic]
  have key : Continuous fun p : unitInterval × {f : Hom n m m // IsIdentityIndex f} ↦
      fun i ↦ (slotEmb (p.2.1.1 i)).toIdentity p.1 :=
    continuous_pi fun i ↦ RectEmb.continuous_uncurry_toIdentity.comp
      (((continuous_slotEmb_apply i).comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)
  have hown : Continuous (ownCubes : (Fin m → RectEmb n) → Hom n m m) :=
    Continuous.subtype_mk (continuous_pi fun i ↦ continuous_inr.comp
      ((continuous_sigmaMk (σ := fun _ : Fin m ↦ RectEmb n)).comp (continuous_apply i))) _
  refine ⟨⟨Hom.id n m, fun _ ↦ rfl⟩, ⟨⟨⟨fun p ↦ ⟨ownCubes fun i ↦
    (slotEmb (p.2.1.1 i)).toIdentity p.1, isIdentityIndex_ownCubes _⟩,
    (hown.comp key).subtype_mk _⟩, fun f ↦ ?_, fun f ↦ ?_⟩⟩⟩
  · refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact ((congrArg (fun c ↦ Sum.inr (Sigma.mk i c)) (RectEmb.toIdentity_zero _)).trans
      (slot_eq_of_isIdentityIndex f.2 i).symm)
  · refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    exact congrArg (fun c ↦ Sum.inr (Sigma.mk i c)) (RectEmb.toIdentity_one _)

/-- The map of pointed sets of a simplex of morphisms does not vary. -/
theorem index_eq_of_simplex {a b l : ℕ} (f : C(stdSimplex ℝ (Fin (l + 1)), Hom n a b))
    (t t' : stdSimplex ℝ (Fin (l + 1))) : Hom.index (f t) = Hom.index (f t') := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (l + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  exact ((isLocallyConstant_hom_index a b).comp_continuous
    f.continuous).apply_eq_of_preconnectedSpace _ _

/-- The singular simplices of morphisms over the identity. -/
def identityPart (a b : CubeFam n) : (SimplicialCategory.sHom a b).Subcomplex :=
  singularIn (X := TopCat.of (a ⟶ b)) {f | IsIdentityIndex f}

theorem rlp_identityPart {a b : CubeFam n} (h : a = b) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (terminal.from (identityPart a b : SSet.{0})) := by
  subst h
  have : ContractibleSpace ({f | IsIdentityIndex f} : Set (TopCat.of (a ⟶ a))) :=
    contractibleSpace_isIdentityIndex (n := n) a
  exact Canon.singularIn.rlp_terminal_from _

end CubeFam

namespace LittleCubesOperad

variable (n) in
/-- The part of the little cubes over one pointed finite set. -/
def objectPart (m : ℕ) : (LittleCubesOperad n).Subcomplex :=
  (Subcomplex.ofSimplex (ComposableArrows.mk₀ (FinPtd.of m) : NFin.{0} _⦋0⦌)).preimage (proj n)

variable {m : ℕ}

/-- The simplices over one pointed finite set have constant chains. -/
theorem mem_objectPart_iff {d : SimplexCategoryᵒᵖ} {S : (LittleCubesOperad n).obj d} :
    S ∈ (objectPart n m).obj d ↔
      (proj n).app d S = (Functor.const (Fin (d.unop.len + 1))).obj (FinPtd.of m) := by
  show (proj n).app d S ∈ (Subcomplex.ofSimplex _).obj d ↔ _
  refine (Subcomplex.mem_ofSimplex_obj_iff _ _).trans ⟨?_, fun h ↦ ⟨SimplexCategory.const d.unop ⦋0⦌ 0, h.symm⟩⟩
  rintro ⟨g, hg⟩
  exact hg.symm

theorem vertex_mem_objectPart (m : ℕ) : vertex n m ∈ (objectPart n m).obj (op ⦋0⦌) :=
  mem_objectPart_iff.2 (ComposableArrows.ext₀ rfl)

/-- The objects of a simplex over `⟨m⟩`. -/
theorem obj_eq_of_mem {d : SimplexCategoryᵒᵖ} {S : (LittleCubesOperad n).obj d}
    (hS : S ∈ (objectPart n m).obj d) (a : Fin (d.unop.len + 1)) : S.obj (pt a) = m :=
  congrArg FinPtd.card (CategoryTheory.Functor.congr_obj (mem_objectPart_iff.1 hS) a)

/-- The morphisms of a simplex over `⟨m⟩` lie over identities. -/
theorem isIdentityIndex_of_mem {l : ℕ} {S : (LittleCubesOperad n) _⦋l⦌}
    (hS : S ∈ (objectPart n m).obj (op ⦋l⦌)) {x y : Fin (l + 1)} {L : SimplexCategoryᵒᵖ}
    (q : Chain.{0} x y L) :
    (S.map (pt x) (pt y)).app L q ∈ (CubeFam.identityPart _ _).obj L := by
  intro t
  let φ := (S.map (pt x) (pt y)).app L q
  let f := TopCat.toSSetObjEquiv (TopCat.of (S.obj (pt x) ⟶ S.obj (pt y))) L φ
  let p : pt x ⟶ pt y := q.obj 0
  obtain ⟨u, hp⟩ : ∃ u, f u = (CoherentNerve.underlying S).map p := by
    refine Exists.intro (stdSimplex.map (SimplexCategory.const ⦋0⦌ L.unop 0) default) ?_
    refine Eq.trans ?_ ((CoherentNerve.underlying_map S p).trans
      (CubeFam.homEquiv'_symm_eq _)).symm
    have h := NatTrans.naturality_apply (S.map (pt x) (pt y))
      (SimplexCategory.const ⦋0⦌ L.unop 0).op q
    have hq : (nerve (pt x ⟶ pt y)).map (SimplexCategory.const ⦋0⦌ L.unop 0).op q =
        SimplicialCategory.homEquiv' _ _ p := ComposableArrows.ext₀ rfl
    rw [← hq]
    erw [h]
    rfl
  have ht : CubeFam.Hom.index (f t) = CubeFam.Hom.index (f u) :=
    CubeFam.index_eq_of_simplex f t u
  have hxy : x ≤ y := CategoryTheory.SimplicialNerve.HornFilling.le_of_chain q
  have hpath : (CoherentNerve.underlying S ⋙ CubeFam.indexFunctor n).map p =
      (CoherentNerve.underlying S ⋙ CubeFam.indexFunctor n).map
        (CoherentNerve.edgePath (ULift.up x) (ULift.up y) hxy) := by
    refine (CoherentNerve.map_underlying_eq_of_hom (CubeFam.isConstantOnEdges_indexFunctor n) S
      ⟨⟨⟨fun v hv ↦ ?_⟩⟩⟩).symm
    rcases hv with rfl | rfl
    exacts [p.left, p.right]
  have hval : ((proj n).app (op ⦋l⦌) S).map (homOfLE hxy) =
      (CoherentNerve.underlying S ⋙ CubeFam.indexFunctor n).map
        (CoherentNerve.edgePath (ULift.up x) (ULift.up y) hxy) := rfl
  have hid := CategoryTheory.Functor.congr_hom (mem_objectPart_iff.1 hS) (homOfLE hxy)
  rw [hval, ← hpath, Functor.comp_map, ← hp] at hid
  intro i
  have hi : CubeFam.Hom.index (f t) i = _ := congrFun (ht.trans hid) i
  rw [hi]
  have key : ∀ {A B : FinPtd.{0}} (e : A = FinPtd.of m) (e' : FinPtd.of m = B) (j : Fin A.card),
      ((eqToHom e ≫ 𝟙 (FinPtd.of m) ≫ eqToHom e' : A ⟶ B) j).map Fin.val = some j.val := by
    intro A B e e' j
    subst e
    subst e'
    rfl
  exact key _ _ i

/-- Equal chains have the same arrow. -/
theorem heq_map_of_eq {F G : ComposableArrows FinPtd.{0} 1} (h : F = G) :
    HEq (F.map' 0 1) (G.map' 0 1) := by
  subst h
  rfl

theorem mem_identityPart_of_heq {a b a' b' : CubeFam n} (ha : a = a') (hb : b = b')
    {L : SimplexCategoryᵒᵖ} {φ : (SimplicialCategory.sHom a b).obj L}
    {φ' : (SimplicialCategory.sHom a' b').obj L} (h : φ ≍ φ')
    (hφ : φ ∈ (CubeFam.identityPart a b).obj L) : φ' ∈ (CubeFam.identityPart a' b').obj L := by
  subst ha hb
  obtain rfl := eq_of_heq h
  exact hφ

/-- Simplices on at most two vertices over `⟨m⟩`: the boundary is that of the constant one. -/
theorem boundary_app_eq_const {j : ℕ} (hj : j < 2) (σ₁ : (∂Δ[j] : SSet.{0}) ⟶ objectPart n m)
    (d : SimplexCategoryᵒᵖ) (s : (∂Δ[j] : SSet.{0}).obj d) :
    ((σ₁.app d s).1) =
      (LittleCubesOperad n).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertex n m) := by
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, (stdSimplex.objEquiv s.1).toOrderHom i ≠ c :=
    not_forall.1 s.2 |>.imp fun c hc i h ↦ hc ⟨i, h⟩
  let v := (∂Δ[j] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s
  have hs : (∂Δ[j] : SSet.{0}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v = s := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_)
    have e₁ : ((stdSimplex.objEquiv s.1).toOrderHom i).val ≠ c.val := fun e ↦ hc i (Fin.ext e)
    have e₂ : ((stdSimplex.objEquiv s.1).toOrderHom 0).val ≠ c.val := fun e ↦ hc 0 (Fin.ext e)
    have b₁ : ((stdSimplex.objEquiv s.1).toOrderHom i).val < j + 1 := Fin.is_lt _
    have b₂ : ((stdSimplex.objEquiv s.1).toOrderHom 0).val < j + 1 := Fin.is_lt _
    have b₃ : c.val < j + 1 := c.isLt
    have b₄ : (⦋j⦌ : SimplexCategory).len = j := rfl
    show ((stdSimplex.objEquiv s.1).toOrderHom 0).val = ((stdSimplex.objEquiv s.1).toOrderHom i).val
    omega
  conv_lhs => rw [← hs]
  rw [NatTrans.naturality_apply σ₁]
  refine congrArg ((LittleCubesOperad n).map _) ?_
  have hv := obj_eq_of_mem (σ₁.app _ v).2 0
  exact CoherentNerve.vertex_ext hv

/-- A boundary over `⟨m⟩` in dimension at least two is filled over `⟨m⟩`. -/
theorem exists_filler {j : ℕ} (σ₁ : (∂Δ[j + 2] : SSet.{0}) ⟶ objectPart n m) :
    ∃ σ : (LittleCubesOperad n) _⦋j + 2⦌, σ ∈ (objectPart n m).obj _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (∂Δ[j + 2] : SSet.{0}).obj d),
        (LittleCubesOperad n).map (stdSimplex.objEquiv s.1).op σ = (σ₁.app d s).1 := by
  let τ : (∂Δ[j + 2] : SSet.{0}) ⟶ SimplicialNerve (CubeFam n) := σ₁ ≫ (objectPart n m).ι
  let i : Fin (j + 2 + 1) := 1
  have h₀ : 0 < i := Fin.zero_lt_one
  have h₁ : i < Fin.last (j + 2) := Fin.lt_def.2 (by simp [i])
  open CategoryTheory.SimplicialNerve.HornFilling in
  have hobj : ∀ x, vertexObj (hornPart τ i) h₀ h₁ x = m := fun x ↦ by
    obtain ⟨c, -, hc⟩ := isSmall_singleton h₀ h₁ x
    have hne : (Finset.univ.erase c).Nonempty :=
      ⟨x, Finset.mem_erase.2 ⟨fun e ↦ hc (Finset.mem_singleton.2 e.symm), Finset.mem_univ _⟩⟩
    rw [← boundaryFace_obj τ h₀ h₁ hne ⟨c, Finset.notMem_erase _ _⟩
      (Finset.mem_erase.2 ⟨fun e ↦ hc (Finset.mem_singleton.2 e.symm), Finset.mem_univ x⟩)]
    exact obj_eq_of_mem (σ₁.app (op ⦋j + 2⦌) ⟨_, retraction_mem_boundary.{0} hne
      ⟨c, Finset.notMem_erase _ _⟩⟩).2 x
  open CategoryTheory.SimplicialNerve.HornFilling in
  obtain ⟨σ, hσ, -⟩ := exists_boundaryFiller τ h₀ h₁
    (fun x y ↦ CubeFam.identityPart (vertexObj (hornPart τ i) h₀ h₁ x)
      (vertexObj (hornPart τ i) h₀ h₁ y))
    (CubeFam.rlp_identityPart ((hobj 0).trans (hobj _).symm))
    (fun {x y z L f g} hf hg t ↦ by
      show CubeFam.IsIdentityIndex (TopCat.toSSetObjEquiv _ L (CoherentNerve.sComp f g) t)
      exact (congrArg CubeFam.IsIdentityIndex (CubeFam.toSSetObjEquiv_sComp f g t)).mpr
        (CubeFam.isIdentityIndex_comp (hf t) (hg t)))
    (fun {x y L} c p hp ↦ by
      refine mem_identityPart_of_heq ?_ ?_ (cast_heq _ _).symm
        (isIdentityIndex_of_mem (σ₁.app (op ⦋j + 2⦌) ⟨_, retraction_mem_boundary.{0}
          ⟨x, (within_erase hp).left⟩ ⟨c, Finset.notMem_erase _ _⟩⟩).2 p)
      · exact boundaryFace_obj τ h₀ h₁ _ _ (within_erase hp).left
      · exact boundaryFace_obj τ h₀ h₁ _ _ (within_erase hp).right)
  refine ⟨σ, mem_objectPart_iff.2 ?_, fun d s ↦ hσ _ _ s.2⟩
  have hedge : ∀ (a b : Fin (j + 2 + 1)) (hab : a ≤ b),
      ((proj n).app (op ⦋j + 2⦌) σ).obj a = FinPtd.of.{0} m ∧
        HEq (((proj n).app (op ⦋j + 2⦌) σ).map (homOfLE hab)) (𝟙 (FinPtd.of.{0} m)) := fun a b hab ↦ by
    let t : ⦋1⦌ ⟶ ⦋j + 2⦌ := SimplexCategory.mkHom ⟨![a, b], fun u v huv ↦ by
      fin_cases u <;> fin_cases v <;> simp_all⟩
    have ht : stdSimplex.objEquiv.symm t ∈ (∂Δ[j + 2] : (Δ[j + 2] : SSet.{0}).Subcomplex).obj _ :=
      fun hsur ↦ by
        have := Fintype.card_le_of_surjective _ hsur
        simp at this
    have hs := mem_objectPart_iff.1
      (Set.mem_of_eq_of_mem (hσ 1 t ht) (σ₁.app (op ⦋1⦌) ⟨_, ht⟩).2)
    have hn := NatTrans.naturality_apply (proj n) t.op σ
    have hs' := hn.symm.trans hs
    refine ⟨CategoryTheory.Functor.congr_obj hs' 0, ?_⟩
    exact heq_map_of_eq hs'
  exact CategoryTheory.Functor.hext (fun a ↦ (hedge a a le_rfl).1) fun a b g ↦
    (hedge a b (leOfHom g)).2

/-- **The part over one pointed finite set is contractible.** -/
theorem rlp_objectPart (n m : ℕ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (terminal.from (objectPart n m : SSet.{0})) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨j⟩
  refine ⟨fun {u v} sq ↦ ?_⟩
  obtain ⟨σ, hm, hσ⟩ : ∃ σ : (LittleCubesOperad n) _⦋j⦌, σ ∈ (objectPart n m).obj _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (∂Δ[j] : SSet.{0}).obj d),
        (LittleCubesOperad n).map (stdSimplex.objEquiv s.1).op σ = (u.app d s).1 := by
    obtain _ | _ | j := j
    · refine ⟨_, vertex_mem_objectPart m, fun d s ↦ ?_⟩
      rw [boundary_app_eq_const (by omega) u]
      exact congrArg (fun g ↦ (LittleCubesOperad n).map (Quiver.Hom.op g) (vertex n m))
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    · refine ⟨_, (objectPart n m).map (SimplexCategory.σ 0).op (vertex_mem_objectPart m),
        fun d s ↦ ?_⟩
      rw [boundary_app_eq_const (by omega) u, ← Functor.map_comp_apply]
      exact congrArg (fun g ↦ (LittleCubesOperad n).map (Quiver.Hom.op g) (vertex n m))
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    · exact exists_filler u
  refine ⟨⟨{
    l := yonedaEquiv.symm (⟨σ, hm⟩ : (objectPart n m : SSet.{0}) _⦋j⦌)
    fac_left := SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext (hσ d s)
    fac_right := terminal.hom_ext _ _ }⟩⟩

end LittleCubesOperad

end InfinityCat

end
