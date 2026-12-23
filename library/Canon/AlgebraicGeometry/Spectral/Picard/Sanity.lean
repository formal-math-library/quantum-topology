/-
Tests for the Picard spaces.  The sum in the group `K(X)` is the tensor product of sheaves: so
tensoring with a sheaf in `K(X)` is onto on classes, the structure sheaf is the neutral element, all
sheaves are invertible, and the kernel of the transition map along `f : U → X` consists of the
sheaves that `f` trivialises.  Line bundles and invertible sheaves are closed under tensor products
and pullbacks.  Examples: the fractional ideals of a discrete valuation ring, and the vector bundles
on finite sets, where the Picard space is the classifying space of the group of invertible functions.
-/
import Canon.AlgebraicGeometry.Spectral.Picard
import Canon.AlgebraicTopology.SimplicialSpace.SemiSegal
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.OrderNerve
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.StrictGroup
import Canon.Lemmas.ComplementaryLemmas.Spectral.FiniteSets.PicardSpaces
import Canon.Lemmas.ComplementaryLemmas.Spectral.LineBundleTensor
import Canon.Lemmas.InfinityCat.KanInvertible

namespace AlgebraicGeometry.Spectral.PicardSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open ComplementaryLemmas ComplementaryLemmas.Spectral

/-- For every class of vertices, the subcategory of equivalences between them consists of the
simplices with invertible edges and vertices in the class. -/
theorem equivalenceCore_eq_invEdgeCore_inf (X : SSet.{w}) (S : X _⦋0⦌ → Prop) :
    X.equivalenceCore S = X.invEdgeCore ⊓ SSet.fullSubcomplex X S := by
  ext n x
  refine ⟨fun h => ⟨fun α => ⟨_, _, _, rfl, h.2 α⟩, h.1⟩, fun h => ⟨h.2, fun α => ?_⟩⟩
  obtain ⟨x₀, x₁, e, he, ⟨I⟩⟩ := h.1 α
  exact ⟨I.ofEq he⟩

/-- A vertex of the commutative group objects is a commutative group object. -/
theorem isSegalCommGroup_homOfVertex {X : SSet.{w}}
    (v : (SSet.commGroupObjects X : SSet.{w}) _⦋0⦌) :
    SSet.IsSegalCommGroup (SSet.homOfVertex v.1) := by
  have h := v.2 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id_apply] at h

theorem comp_hom_eq {D : Type*} [Category* D] {T M N N' : D} (e : N ≅ N') {m : T ⟶ M} {p : M ⟶ N}
    {a : T ⟶ N'} (h : m ≫ p = a ≫ e.inv) : m ≫ p ≫ e.hom = a := by
  rw [← Category.assoc, h, Category.assoc, e.inv_hom_id, Category.comp_id]

/-- Vertices of a Kan complex that are joined by an edge are equivalent. -/
theorem areEquivalent_of_edge {Y : SSet.{w}} [SSet.KanComplex Y] {x y : Y _⦋0⦌}
    (e : SSet.Edge x y) : SSet.AreEquivalent x y := by
  obtain ⟨I⟩ := (InfinityCat.isInvertibleEdge_of_kanComplex e).nonempty_invStruct
  exact ⟨@asIso _ _ _ _ _ (SSet.isIso_homMk_of_invStruct I)⟩

theorem edge_mem_equivalenceCore {X : SSet.{w}} {S : X _⦋0⦌ → Prop} {x y : X _⦋0⦌}
    {e : SSet.Edge x y} (I : e.InvStruct) (hx : S x) (hy : S y) :
    e.edge ∈ (X.equivalenceCore S).obj (op ⦋1⦌) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · obtain h | h : f.toOrderHom 0 = 0 ∨ f.toOrderHom 0 = 1 := by lia
    · obtain rfl : f = SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ h
      exact e.src_eq.symm ▸ hx
    · obtain rfl : f = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ h
      exact e.tgt_eq.symm ▸ hy
  · by_cases h : f.toOrderHom 0 = f.toOrderHom 1
    · obtain ⟨i, rfl⟩ : ∃ i, f = SimplexCategory.σ 0 ≫ SimplexCategory.const _ _ i :=
        ⟨f.toOrderHom 0, SimplexCategory.Hom.ext_one_left _ _ rfl h.symm⟩
      exact ⟨(SSet.Edge.InvStruct.invStructId (X.map _ e.edge)).ofEq
        (Functor.map_comp_apply X _ (SimplexCategory.σ 0).op e.edge).symm⟩
    · have h' : f.toOrderHom 0 ≤ f.toOrderHom 1 := f.toOrderHom.monotone (by decide)
      obtain rfl : f = 𝟙 _ := SimplexCategory.Hom.ext_one_left _ _
        (show f.toOrderHom 0 = 0 by lia) (show f.toOrderHom 1 = 1 by lia)
      exact ⟨I.ofEq (by rw [op_id, CategoryTheory.Functor.map_id_apply]; rfl)⟩

section Classes

variable (C : QCohStacks.{w}) {X Y : C.dmStacks _⦋0⦌}

/-- Line bundles are invertible sheaves. -/
theorem lineBundles_le_invertibleSheaves (X : C.dmStacks _⦋0⦌) :
    C.lineBundles X ≤ C.invertibleSheaves X :=
  fun _ _ h => ⟨fun f => isInvertibleSheaf_of_isLineBundle C (h.1 f), h.2⟩

/-- Tensor products and pullbacks of line bundles are line bundles. -/
theorem lineBundles_stable (f : SSet.Edge Y X) :
    SSet.Subcomplex.range (((C.lineBundles X).ι ⊗ₘ (C.lineBundles X).ι) ≫ C.tensor X) ≤
        C.lineBundles X ∧
      C.lineBundles X ≤ (C.lineBundles Y).preimage (C.pullback f) :=
  ⟨range_tensor_lineBundles_le C X, lineBundles_le_preimage_pullback C f⟩

/-- Tensor products and pullbacks of invertible sheaves are invertible sheaves. -/
theorem invertibleSheaves_stable (f : SSet.Edge Y X) :
    SSet.Subcomplex.range (((C.invertibleSheaves X).ι ⊗ₘ (C.invertibleSheaves X).ι) ≫ C.tensor X) ≤
        C.invertibleSheaves X ∧
      C.invertibleSheaves X ≤ (C.invertibleSheaves Y).preimage (C.pullback f) :=
  ⟨range_tensor_invertibleSheaves_le C X,
    invertibleSheaves_le_preimage_pullback C f⟩

end Classes

variable {C : QCohStacks.{w}} {S : ∀ X, C.qcoh X _⦋0⦌ → Prop}
  [∀ X, SSet.KanComplex ((C.qcoh X).equivalenceCore (S X) : SSet.{w})]
  (G : C.TensorGroup fun X => (C.qcoh X).equivalenceCore (S X)) {X U : C.dmStacks _⦋0⦌}

/-- A sheaf in the class `S`, as a vertex of the space of sheaves in `S`. -/
def sheafVertex (L : C.qcoh X _⦋0⦌) (hL : S X L) :
    ((C.qcoh X).equivalenceCore (S X) : SSet.{w}) _⦋0⦌ :=
  ⟨L, fun f => by
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rwa [op_id, CategoryTheory.Functor.map_id_apply],
  fun f => by
    obtain rfl : f = SimplexCategory.σ 0 := Subsingleton.elim _ _
    exact ⟨(SSet.Edge.InvStruct.invStructId L).ofEq rfl⟩⟩

/-- The class of a sheaf in the class `S`, a morphism from the point to `M⟨1⟩`. -/
noncomputable def sheafClass (L : C.qcoh X _⦋0⦌) (hL : S X L) :
    homotopyType.obj pointKan ⟶ (C.segalAt G.group X).obj (show FinBasedSet.Skel from (1 : ℕ)) :=
  homotopyType.map (pointMap (L := ⟨(C.qcoh X).equivalenceCore (S X), inferInstance⟩)
    (sheafVertex L hL)) ≫ (G.underlying X).inv

omit [∀ X, SSet.KanComplex ((C.qcoh X).equivalenceCore (S X) : SSet.{w})] in
theorem mem_of_vertex (x : ((C.qcoh X).equivalenceCore (S X) : SSet.{w}) _⦋0⦌) : S X x.1 := by
  have h := x.2.1 (𝟙 _)
  rwa [op_id, CategoryTheory.Functor.map_id_apply] at h

/-- Every morphism from the point is the class of a sheaf. -/
theorem exists_sheafClass_eq (m : homotopyType.obj pointKan ⟶
    (C.segalAt G.group X).obj (show FinBasedSet.Skel from (1 : ℕ))) :
    ∃ (L : C.qcoh X _⦋0⦌) (hL : S X L), sheafClass G L hL = m := by
  obtain ⟨x, hx⟩ := exists_homotopyType_map_pointMap_eq (m ≫ (G.underlying X).hom)
  exact ⟨x.1, mem_of_vertex x, (Iso.comp_inv_eq _).2 hx⟩

/-- Two sheaves have one class exactly when they are equivalent. -/
theorem sheafClass_eq_iff {L M : C.qcoh X _⦋0⦌} (hL : S X L) (hM : S X M) :
    sheafClass G L hL = sheafClass G M hM ↔ SSet.AreEquivalent L M := by
  have := C.qcoh_quasicategory X
  refine (cancel_mono _).trans ((homotopyType_map_pointMap_eq_iff _ _).trans
    ⟨fun ⟨e⟩ => ?_, fun h => ?_⟩)
  · exact areEquivalent_map ((C.qcoh X).equivalenceCore (S X)).ι
      (areEquivalent_of_edge e)
  · obtain ⟨i⟩ := h
    obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq i.hom
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e (he ▸ inferInstance)
    exact ⟨SSet.Edge.mk ⟨e.edge, edge_mem_equivalenceCore I hL hM⟩ (Subtype.ext e.src_eq)
      (Subtype.ext e.tgt_eq)⟩

/-- The sum of the classes of two sheaves is the class of their tensor product. -/
theorem comp_fold_eq {L M : C.qcoh X _⦋0⦌} (hL : S X L) (hM : S X M)
    (m : homotopyType.obj pointKan ⟶ (C.segalAt G.group X).obj (show FinBasedSet.Skel from (2 : ℕ)))
    (h₀ : m ≫ (C.segalAt G.group X).map (FinBasedSet.rho 2 0) = sheafClass G L hL)
    (h₁ : m ≫ (C.segalAt G.group X).map (FinBasedSet.rho 2 1) = sheafClass G M hM) :
    ∃ hLM : S X ((C.tensor X).app _ (L, M)),
      m ≫ (C.segalAt G.group X).map (FinBasedSet.fold 2) = sheafClass G _ hLM := by
  have h := G.mul X pointKan (SSet.yonedaEquiv.symm (sheafVertex L hL))
    (SSet.yonedaEquiv.symm (sheafVertex M hM)) m (comp_hom_eq (G.underlying X) h₀)
    (comp_hom_eq (G.underlying X) h₁)
  let v : ((C.qcoh X).equivalenceCore (S X) : SSet.{w}) _⦋0⦌ := SSet.yonedaEquiv
    (lift (SSet.yonedaEquiv.symm (sheafVertex L hL)) (SSet.yonedaEquiv.symm (sheafVertex M hM)) ≫
      SSet.Subcomplex.lift _ (G.range_tensor_le X))
  have hv : v.1 = (C.tensor X).app _ (L, M) := by
    have h₁ (z : ((C.qcoh X).equivalenceCore (S X) : SSet.{w}) _⦋0⦌) :
        (SSet.yonedaEquiv.symm z).app _ (SSet.yonedaEquiv (𝟙 Δ[0])) = z := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    exact congrArg ((C.tensor X).app _) (Prod.ext (congrArg Subtype.val (h₁ (sheafVertex L hL)))
      (congrArg Subtype.val (h₁ (sheafVertex M hM))))
  have hLM : S X ((C.tensor X).app _ (L, M)) := hv ▸ mem_of_vertex v
  refine ⟨hLM, (Iso.eq_comp_inv _).2 (((Category.assoc _ _ _).trans h).trans
    (congrArg homotopyType.map (ObjectProperty.hom_ext _ ?_)))⟩
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
    (congrArg SSet.yonedaEquiv.symm (show v = sheafVertex _ hLM from Subtype.ext hv))

include G in
/-- Tensoring with a sheaf is onto on classes: every `M` is `L ⊗ N` for some `N`. -/
theorem exists_areEquivalent_tensor {L M : C.qcoh X _⦋0⦌} (hL : S X L) (hM : S X M) :
    ∃ N, S X N ∧ SSet.AreEquivalent ((C.tensor X).app _ (L, N)) M := by
  obtain ⟨l⟩ := (isSegalCommGroup_homOfVertex
    (G.group.app _ (ULift.up (SSet.opObjEquiv.symm X)))).2
  obtain ⟨m, h₀, h⟩ := BinaryFan.IsLimit.lift' l (sheafClass G L hL) (sheafClass G M hM)
  obtain ⟨N, hN, h₁⟩ := exists_sheafClass_eq G (m ≫ (C.segalAt G.group X).map (FinBasedSet.rho 2 1))
  obtain ⟨hLN, h'⟩ := comp_fold_eq G hL hN m h₀ h₁.symm
  exact ⟨N, hN, (sheafClass_eq_iff G hLN hM).1 (h'.symm.trans h)⟩

include G in
/-- If the structure sheaf is in the class then all sheaves in the class are invertible. -/
theorem isInvertibleSheaf_of_mem (hX : S X (C.structureSheaf X)) {L : C.qcoh X _⦋0⦌}
    (hL : S X L) : C.IsInvertibleSheaf X L :=
  (exists_areEquivalent_tensor G hL hX).imp fun _ => And.right

/-- The map `⟨0⟩ → ⟨n⟩` of pointed finite sets. -/
def fromZero (n : ℕ) : (show FinBasedSet.Skel from (0 : ℕ)) ⟶ (show FinBasedSet.Skel from n) :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

theorem fromZero_comp {m n : ℕ} (f : (show FinBasedSet.Skel from m) ⟶
    (show FinBasedSet.Skel from n)) : fromZero m ≫ f = fromZero n :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun _ =>
    f.hom.hom.map_point)))

/-- The structure sheaf is the neutral element of the group. -/
theorem sheafClass_structureSheaf (hX : S X (C.structureSheaf X))
    (z : homotopyType.obj pointKan ⟶
      (C.segalAt G.group X).obj (show FinBasedSet.Skel from (0 : ℕ))) :
    z ≫ (C.segalAt G.group X).map (fromZero 1) = sheafClass G _ hX := by
  obtain ⟨E, hE, h⟩ := exists_sheafClass_eq G (z ≫ (C.segalAt G.group X).map (fromZero 1))
  have hz (f : (show FinBasedSet.Skel from (2 : ℕ)) ⟶ (show FinBasedSet.Skel from (1 : ℕ))) :
      (z ≫ (C.segalAt G.group X).map (fromZero 2)) ≫ (C.segalAt G.group X).map f =
        sheafClass G E hE := by
    rw [Category.assoc, ← Functor.map_comp, fromZero_comp, h]
  obtain ⟨hEE, h'⟩ := comp_fold_eq G hE hE _ (hz _) (hz _)
  obtain ⟨N, -, hN⟩ := exists_areEquivalent_tensor G hE hX
  have e := (sheafClass_eq_iff G hE hEE).1 ((hz _).symm.trans h')
  rw [← h, sheafClass_eq_iff]
  -- `E ≃ E ⊗ O ≃ E ⊗ (E ⊗ N) ≃ (E ⊗ E) ⊗ N ≃ E ⊗ N ≃ O`
  refine (C.tensor_structureSheaf X E).elim fun i => ?_
  refine (areEquivalent_tensor (⟨Iso.refl _⟩ : SSet.AreEquivalent E E) hN).elim fun j => ?_
  refine (C.tensor_assoc X E E N).elim fun k => ?_
  exact (areEquivalent_tensor e (⟨Iso.refl _⟩ : SSet.AreEquivalent N N)).elim fun l =>
    hN.map fun n => i.symm ≪≫ j.symm ≪≫ k.symm ≪≫ l.symm ≪≫ n

theorem comp_inv_comp_eq {D : Type*} [Category* D] {P M M' N N' : D} {u : M ≅ N} {u' : M' ≅ N'}
    {g : M ⟶ M'} {p : N ⟶ N'} (h : g ≫ u'.hom = u.hom ≫ p) {a : P ⟶ N} :
    (a ≫ u.inv) ≫ g = (a ≫ p) ≫ u'.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The transition map along `f : U → X` takes the class of a sheaf to the class of its pullback. -/
theorem sheafClass_pullback (f : SSet.Edge U X)
    (g : SSet.Edge
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm X))).1))
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm U))).1)))
    (hg : g.edge = (G.group ≫ (SSet.commGroupObjects _).ι ≫ SSet.evalAt _
      (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _
        (ULift.up (SSet.opObjEquiv.symm f.edge))) {L : C.qcoh X _⦋0⦌} (hL : S X L) :
    ∃ h : S U ((C.pullback f).app _ L),
      sheafClass G L hL ≫ SSet.Truncated.HomotopyCategory.homMk g.toTruncated =
        sheafClass G _ h := by
  let p : ((C.qcoh X).equivalenceCore (S X) : SSet.{w}) ⟶
      ((C.qcoh U).equivalenceCore (S U) : SSet.{w}) :=
    SSet.Subcomplex.homOfLE (G.le_preimage_pullback f) ≫
      SSet.Subcomplex.fromPreimage _ (C.pullback f)
  have hL' : S U ((C.pullback f).app _ L) := mem_of_vertex (p.app _ (sheafVertex L hL))
  refine ⟨hL', (comp_inv_comp_eq (G.map_pullback f g hg)).trans
    (congrArg (· ≫ (G.underlying U).inv) ((homotopyType.map_comp _ _).symm.trans
      (congrArg homotopyType.map (ObjectProperty.hom_ext _ ?_))))⟩
  exact (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm rfl)

/-- The kernel of the transition map along `f : U → X` are the sheaves trivialised by `f`. -/
theorem sheafClass_comp_eq_neutral_iff (f : SSet.Edge U X)
    (g : SSet.Edge
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm X))).1))
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm U))).1)))
    (hg : g.edge = (G.group ≫ (SSet.commGroupObjects _).ι ≫ SSet.evalAt _
      (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _
        (ULift.up (SSet.opObjEquiv.symm f.edge))) (hU : S U (C.structureSheaf U))
    (z : homotopyType.obj pointKan ⟶
      (C.segalAt G.group U).obj (show FinBasedSet.Skel from (0 : ℕ)))
    {L : C.qcoh X _⦋0⦌} (hL : S X L) :
    sheafClass G L hL ≫ SSet.Truncated.HomotopyCategory.homMk g.toTruncated =
        z ≫ (C.segalAt G.group U).map (fromZero 1) ↔
      SSet.AreEquivalent ((C.pullback f).app _ L) (C.structureSheaf U) := by
  obtain ⟨h, h'⟩ := sheafClass_pullback G f g hg hL
  exact (Eq.congr h' (sheafClass_structureSheaf G hU z)).trans (sheafClass_eq_iff G h hU)

/-- If the transition map along `f : U → X` is an equivalence, then sheaves with equivalent
pullbacks are equivalent. -/
theorem areEquivalent_of_pullback (f : SSet.Edge U X)
    (g : SSet.Edge
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm X))).1))
      (SSet.segalUnderlying (SSet.homOfVertex
        (G.group.app _ (ULift.up (SSet.opObjEquiv.symm U))).1)))
    (hg : g.edge = (G.group ≫ (SSet.commGroupObjects _).ι ≫ SSet.evalAt _
      (nerveEquiv.symm (AsSmall.up.obj (show FinBasedSet.Skel from (1 : ℕ))))).app _
        (ULift.up (SSet.opObjEquiv.symm f.edge)))
    (h : IsIso (SSet.Truncated.HomotopyCategory.homMk g.toTruncated)) {L M : C.qcoh X _⦋0⦌}
    (hL : S X L) (hM : S X M)
    (e : SSet.AreEquivalent ((C.pullback f).app _ L) ((C.pullback f).app _ M)) :
    SSet.AreEquivalent L M := by
  obtain ⟨hL', eL⟩ := sheafClass_pullback G f g hg hL
  obtain ⟨hM', eM⟩ := sheafClass_pullback G f g hg hM
  rw [← sheafClass_eq_iff G hL hM]
  refine (cancel_mono (SSet.Truncated.HomotopyCategory.homMk g.toTruncated)).1 ?_
  exact eL.trans (((sheafClass_eq_iff G hL' hM').2 e).trans eM.symm)

/-- If all line bundles on `X` are trivial then `Pic(X)` is connected. -/
theorem hom_pic_ext {C : QCohStacks.{w}} (Q : C.PicardSpaces) (X : C.dmStacks _⦋0⦌)
    (h : ∀ L, C.IsLineBundle X L → SSet.AreEquivalent L (C.structureSheaf X))
    (m m' : homotopyType.obj pointKan ⟶
      (C.segalAt Q.pic.group X).obj (show FinBasedSet.Skel from (1 : ℕ))) : m = m' := by
  have (X : C.dmStacks _⦋0⦌) :
      SSet.KanComplex ((C.qcoh X).equivalenceCore (C.IsLineBundle X) : SSet.{w}) :=
    inferInstanceAs (SSet.KanComplex (C.lineBundles X : SSet.{w}))
  obtain ⟨L, hL, hm⟩ := exists_sheafClass_eq Q.pic (X := X) m
  obtain ⟨M, hM, hm'⟩ := exists_sheafClass_eq Q.pic (X := X) m'
  refine hm.symm.trans (Eq.trans ((sheafClass_eq_iff Q.pic hL hM).2 ?_) hm')
  exact (h L hL).map2 (fun i j => i ≪≫ j.symm) (h M hM)

section ClassifyingStack

variable {V : SSet.{w}} {q : V ⟶ InfinityCat.NFin.{w}} {C : QCohStacks.{w}} (Q : C.PicardSpaces)
  (spet : (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) ⟶ C.dmStacks.op)

/-- Equivalent rings have equivalent Picard spaces, as commutative monoids. -/
theorem areEquivalent_classifyingStack
    {A B : (SSet.uliftFunctor.{w + 1}.obj
      (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w})) _⦋0⦌} (h : SSet.AreEquivalent A B) :
    SSet.AreEquivalent ((Q.classifyingStack spet).app _ A) ((Q.classifyingStack spet).app _ B) :=
  areEquivalent_map _ h

/-- If all line bundles on `Spét A` are trivial then `BGL₁(A)` is connected. -/
theorem hom_classifyingStack_ext (A : (ComplementaryLemmas.connectiveEInfinityRings q : SSet.{w}) _⦋0⦌)
    (h : ∀ L, C.IsLineBundle (SSet.opObjEquiv (spet.app _ A)) L →
      SSet.AreEquivalent L (C.structureSheaf _))
    (m m' : homotopyType.obj pointKan ⟶ SSet.Truncated.HomotopyCategory.mk
      (SSet.segalUnderlying (SSet.homOfVertex ((Q.classifyingStack spet).app _ (ULift.up A)).1))) :
    m = m' :=
  hom_pic_ext Q (SSet.opObjEquiv (spet.app _ A)) h m m'

end ClassifyingStack

section Example

open ComplementaryLemmas.OrderNerve
open FiniteSets (areEquivalent_of_eq)

variable {P : Type} [LinearOrderedCommGroupWithZero P]

theorem isEquivalence_of_eq {x y : (nerve P) _⦋0⦌} (h : x = y) (e : SSet.Edge x y) :
    e.IsEquivalence := by
  subst h
  rw [edge_ext e (SSet.Edge.id x)]
  exact SSet.isIso_homMk_of_invStruct (SSet.Edge.InvStruct.invStructId x)

/-- Two stacks `U → X`, the spectra of a discrete valuation ring and of its completion. The sheaves
on each are the fractional ideals and zero with their inclusions, that is, the elements of the value
group with zero `P`. Pullback keeps the values, and the étale surjections are the identities. -/
noncomputable def idealSheaves (P : Type) [LinearOrderedCommGroupWithZero P] : QCohStacks.{0} where
  dmStacks := nerve (Fin 2)
  qcoh _ := nerve P
  tensor _ := OrderNerve.mul
  structureSheaf _ := nerveEquiv.symm 1
  tensor_structureSheaf _ L := areEquivalent_of_eq (simplex_ext fun _ => mul_one _)
  tensor_assoc _ L M N := areEquivalent_of_eq (simplex_ext fun _ => mul_assoc _ _ _)
  tensor_comm _ L M := areEquivalent_of_eq (simplex_ext fun _ => mul_comm _ _)
  pullback _ := 𝟙 _
  pullback_structureSheaf _ := ⟨Iso.refl _⟩
  pullback_tensor _ _ _ := ⟨Iso.refl _⟩
  pullback_comp _ _ := ⟨Iso.refl _⟩
  pullback_id _ _ := ⟨Iso.refl _⟩
  IsEtaleSurjection {U X} _ := U = X
  isEtaleSurjection_id _ := rfl
  isEtaleSurjection_comp _ h h' := h'.trans h
  exists_baseChange {U X Y} f g hf := by
    subst hf
    exact ⟨Y, SSet.Edge.id Y, g, g, rfl, nonempty_compStruct _ _ _, nonempty_compStruct _ _ _⟩
  isIso_of_isIso_pullback _ _ _ _ e he := isEquivalence_of_eq (eq_of_iso (@asIso _ _ _ _ _ he)) e
  dual _ L := nerveEquiv.symm (nerveEquiv L)⁻¹
  ev _ L := edge (mul_inv_le_one (a := nerveEquiv L))
  isIso_ev _ L h := isEquivalence_of_eq (by
    obtain rfl := eq_of_iso h.some
    exact simplex_ext fun _ => mul_inv_cancel₀ one_ne_zero) _
  pullback_ev _ _ _ _ := ⟨Iso.refl _, Iso.refl _, hom_ext _ _⟩

variable {H : Subgroup Pˣ}

/-- The invertible ideals with values in a group `H`, as a family. -/
abbrev unitOf (t : Fin 1 → Additive H) : P := ((t 0).toMul : Pˣ)

theorem unitOf_injective : Function.Injective (unitOf (H := H)) := fun s t h =>
  funext fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact congrArg Additive.ofMul (Subtype.ext (Units.ext h))

variable (K : ∀ X : (idealSheaves P).dmStacks _⦋0⦌, ((idealSheaves P).qcoh X).Subcomplex)
  [∀ X, SSet.KanComplex (K X : SSet.{0})]
  (hK : ∀ X {d} (x : (nerve P).obj d),
    x ∈ (K X).obj d ↔ ∃ t, x = (constAt (unitOf (H := H))).app _ t)

/-- The group `H` is the space of the sheaves with values in `H`. -/
noncomputable def unitsIso (X : (idealSheaves P).dmStacks _⦋0⦌) :
    (groupPowers (Additive H)).obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ ⟨K X, inferInstance⟩ :=
  ObjectProperty.isoMk _ (@asIso _ _ _ _ (SSet.Subcomplex.lift (constAt (unitOf (H := H))) (by
      rintro d _ ⟨t, rfl⟩
      exact (hK X _).2 ⟨t, rfl⟩))
    (isIso_lift_constAt unitOf_injective _ fun hx => (hK X _).1 hx))

theorem isSegalCommGroup_units (H : Subgroup Pˣ) : SSet.IsSegalCommGroup
    (segalNerve.{0, 1} (groupPowers (Additive H)) ≫ CoherentNerve.ofNerve _) :=
  isSegalCommGroup_discreteGroup

/-- The sum of two elements of the group is their product in the ordered monoid. -/
theorem unitOf_fold (a : Fin 2 → Additive H) :
    unitOf ((powers (Additive H)).map (FinBasedSet.fold 2) a) =
      unitOf ((powers (Additive H)).map (FinBasedSet.rho 2 0) a) *
        unitOf ((powers (Additive H)).map (FinBasedSet.rho 2 1) a) := by
  rw [powers_map_fold, powers_map_rho, powers_map_rho, Fin.sum_univ_two]
  rfl

/-- A group of fractional ideals is a group of sheaves under the tensor product. -/
noncomputable def idealGroup : (idealSheaves P).TensorGroup K where
  group := SSet.const (groupVertex _ (isSegalCommGroup_units H))
  underlying X := strictUnderlying (eqToIso (segalDiagram_const (isSegalCommGroup_units H) _))
    (unitsIso K hK X)
  range_tensor_le X := by
    rintro d _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
    obtain ⟨s, rfl⟩ := (hK X x).1 hx
    obtain ⟨t, rfl⟩ := (hK X y).1 hy
    exact (hK X _).2 ⟨fun i => s i + t i, simplex_ext fun _ => rfl⟩
  mul X T a b m ha hb := comp_fold_strictUnderlying _ (unitsIso K hK X)
    (nonempty_homotopy_of_eq (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _
      fun (a : Fin 2 → Additive H) => Subtype.ext (simplex_ext fun i => unitOf_fold a)))) ha hb
  le_preimage_pullback {U X} f d x hx := (hK U x).2 ((hK X x).1 hx)
  map_pullback {U X} f g hg := homMk_comp_strictUnderlying
    (segalDiagram_const (isSegalCommGroup_units H) _)
    (segalDiagram_const (isSegalCommGroup_units H) _) g _ (hg.trans (const_comp_app_one _ _ _))
    (unitsIso K hK X) (unitsIso K hK U) rfl

/-- A simplex of the nerve is constant at a member of a family if its edges are invertible and its
first vertex is. -/
theorem mem_equivalenceCore_iff {S : (nerve P) _⦋0⦌ → Prop}
    (hS : ∀ L, S L ↔ ∃ h : H, nerveEquiv L = (h : Pˣ)) {d : SimplexCategoryᵒᵖ}
    (x : (nerve P).obj d) : x ∈ ((nerve P).equivalenceCore S).obj d ↔
      ∃ t, x = (constAt (unitOf (H := H))).app _ t := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hS _).1 (hx.1 (SimplexCategory.const _ _ 0))
    exact ⟨fun _ => Additive.ofMul a, simplex_ext fun i => (eq_const hx.2 i).trans ha⟩
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => (hS _).2 ⟨(t 0).toMul, rfl⟩, fun _ => ⟨(SSet.Edge.InvStruct.invStructId
      (nerveEquiv.symm (unitOf t))).ofEq (simplex_ext fun _ => rfl)⟩⟩

theorem isInvertibleSheaf_iff {X : (idealSheaves P).dmStacks _⦋0⦌} (L : (nerve P) _⦋0⦌) :
    (idealSheaves P).IsInvertibleSheaf X L ↔ ∃ h : (⊤ : Subgroup Pˣ), nerveEquiv L = (h : Pˣ) := by
  refine ⟨fun ⟨L', ⟨e⟩⟩ => ?_, fun ⟨a, ha⟩ => ⟨nerveEquiv.symm (a⁻¹ : Pˣ),
    areEquivalent_of_eq (nerveEquiv.injective ?_)⟩⟩
  · obtain ⟨a, ha⟩ := IsUnit.of_mul_eq_one (nerveEquiv L') (congrArg nerveEquiv (eq_of_iso e))
    exact ⟨⟨a, trivial⟩, ha.symm⟩
  · change nerveEquiv L * (a⁻¹ : Pˣ) = 1
    rw [ha, Units.mul_inv]

theorem isLineBundle_iff {X : (idealSheaves P).dmStacks _⦋0⦌} (L : (nerve P) _⦋0⦌) :
    (idealSheaves P).IsLineBundle X L ↔ ∃ h : (⊥ : Subgroup Pˣ), nerveEquiv L = (h : Pˣ) := by
  refine ⟨fun ⟨U, f, hf, ⟨e⟩⟩ => ⟨1, congrArg nerveEquiv (eq_of_iso e)⟩, fun ⟨h, hL⟩ =>
    ⟨X, SSet.Edge.id X, rfl, areEquivalent_of_eq (nerveEquiv.injective ?_)⟩⟩
  obtain rfl := Subsingleton.elim h 1
  exact hL

/-- **The Picard spaces of a discrete valuation ring and of its completion.** -/
noncomputable def idealPicardSpaces : (idealSheaves P).PicardSpaces where
  pic := idealGroup _ fun _ _ => mem_equivalenceCore_iff isLineBundle_iff
  picNatural := idealGroup _ fun _ _ => mem_equivalenceCore_iff isInvertibleSheaf_iff

end Example

section FiniteSets

variable (k : Type w) [Field k]

/-- **The Picard spaces of finite sets**, which are schemes over a field `k`. -/
noncomputable def finitePicardSpaces : (FiniteSets.sheaves k).PicardSpaces :=
  FiniteSets.picardSpaces k

/-- The Picard space of a finite set is the classifying space of the group of invertible functions,
since all line bundles are trivial. -/
theorem nonempty_iso_lineBundles (X : (FiniteSets.sheaves k).dmStacks _⦋0⦌) :
    Nonempty (classifyingSpace.obj ((FiniteSets.functions k).obj (op (nerveEquiv X))) ⋙
      forget AddCommGrpCat ≅ ((FiniteSets.sheaves k).lineBundles X : SSet.{w})) :=
  ⟨(firstPower _).symm ≪≫ (ObjectProperty.ι _).mapIso (FiniteSets.linesIso
    (FiniteSets.sheaves k).lineBundles
    (fun _ _ => FiniteSets.mem_equivalenceCore_iff FiniteSets.isLineBundle_iff) X)⟩

end FiniteSets

end AlgebraicGeometry.Spectral.PicardSanity
