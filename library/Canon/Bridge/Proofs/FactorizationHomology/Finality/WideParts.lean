import Canon.Bridge.Proofs.FactorizationHomology.Finality.ComponentParts
import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Parts over a class of arrows of a category

For a simplicial set over the nerve of a category and a class of arrows containing the identities
and closed under composition, the simplices with all arrows in the class form a subcomplex, a
quasicategory if the whole is one. A map over the nerve which is a weak equivalence on a space of
maps is one on the space of maps in these parts, which is a union of components.

## Main definitions

* `SSet.widePart`, `SSet.widePartMap`

## Main results

* `SSet.quasicategory_widePart`
* `SSet.isWeakEquivalence_fibreMap_widePartMap`
* `SSet.exists_isEquivalenceEdge_widePart`
-/

open CategoryTheory Simplicial Opposite

namespace SSet

variable {I : Type} [SmallCategory I] {X Z : SSet.{0}} (p : X ⟶ CategoryTheory.nerve I)
  (W : MorphismProperty I)

/-- The simplices all of whose arrows lie in a class. -/
def widePart : X.Subcomplex where
  obj m := {σ | ∀ (i j : Fin (m.unop.len + 1)) (h : i ≤ j), W ((p.app m σ).map (homOfLE h))}
  map {m m'} g σ hσ := fun i j h ↦ by
    have key : ∀ c : ComposableArrows I m'.unop.len,
        c = (CategoryTheory.nerve I).map g (p.app m σ) → W (c.map (homOfLE h)) := by
      rintro _ rfl
      exact hσ _ _ (g.unop.toOrderHom.monotone h)
    exact key _ (NatTrans.naturality_apply p g σ)

variable {p W}

/-- Arrows of a chain lie in a multiplicative class when those between neighbours do. -/
theorem map_mem_of_succ [W.IsMultiplicative] {k : ℕ} (c : ComposableArrows I k)
    (hc : ∀ i : Fin k, W (c.map (homOfLE (Fin.castSucc_le_succ i)))) (i j : Fin (k + 1))
    (h : i ≤ j) : W (c.map (homOfLE h)) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm h (Fin.zero_le _)
    exact (c.map_id (0 : Fin (k + 1))).symm ▸ W.id_mem _
  | succ j hj =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact (c.map_id (j.succ : Fin (k + 1))).symm ▸ W.id_mem _
    · have hij : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hlt
      rw [show homOfLE h = homOfLE hij ≫ homOfLE (Fin.castSucc_le_succ j) from rfl, c.map_comp]
      exact W.comp_mem _ _ (hj hij) (hc j)

variable (p W)

/-- The part over a class of arrows of a quasicategory is one. -/
theorem quasicategory_widePart [Quasicategory X] [W.IsMultiplicative] :
    Quasicategory (widePart p W : SSet.{0}) where
  hornFilling' n k σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ (widePart p W).ι)
    have hrange : Subcomplex.range σ ≤ widePart p W := by
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
      refine map_mem_of_succ _ fun j ↦ ?_
      let e : (Λ[n + 2, k] : SSet.{0}) _⦋1⦌ := horn.primitiveEdge h0 hn j
      have he : σ.app _ e.1 ∈ (widePart p W).obj (op ⦋1⦌) := by
        have h₁ : (σ₀.app (op ⦋1⦌) e).1 = σ.app _ e.1 :=
          congrArg (fun φ ↦ φ.app (op ⦋1⦌) e) hσ
        exact h₁ ▸ (σ₀.app (op ⦋1⦌) e).2
      let φ : ⦋1⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.mkOfSucc j
      have hφ : σ.app _ e.1 = X.map φ.op (yonedaEquiv σ) := by
        have h₁ := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv σ) φ
        rw [Equiv.symm_apply_apply] at h₁
        refine Eq.trans (congrArg (σ.app _) ?_) h₁
        exact stdSimplex.objEquiv.injective (by
          ext i : 3
          fin_cases i <;> rfl)
      rw [hφ] at he
      have key : ∀ c : ComposableArrows I 1,
          c = (CategoryTheory.nerve I).map φ.op (p.app _ (yonedaEquiv σ)) →
          W (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) →
          W ((p.app _ (yonedaEquiv σ)).map (homOfLE (Fin.castSucc_le_succ j))) := by
        rintro _ rfl h
        exact h
      exact key _ (NatTrans.naturality_apply p φ.op (yonedaEquiv σ)) (he 0 1 (Fin.zero_le _))
    refine ⟨Subcomplex.lift σ hrange, ?_⟩
    rw [← cancel_mono (widePart p W).ι, Category.assoc, Subcomplex.lift_ι]
    exact hσ

variable (f : X ⟶ Z) (r : Z ⟶ CategoryTheory.nerve I) {p W} (hp : f ≫ r = p)

include hp in
theorem mem_widePart_iff_of_comp {m : SimplexCategoryᵒᵖ} (σ : X.obj m) :
    σ ∈ (widePart p W).obj m ↔ f.app m σ ∈ (widePart r W).obj m := by
  subst hp
  rfl

variable (W) in
/-- A map over the nerve on the parts over a class of arrows. -/
noncomputable def widePartMap : (widePart p W : SSet.{0}) ⟶ widePart r W :=
  Subcomplex.lift ((widePart p W).ι ≫ f) (by
    rintro m - ⟨σ, rfl⟩
    exact (mem_widePart_iff_of_comp f r hp σ.1).1 σ.2)

section Fibre

variable {r} {a : (Δ[0] : SSet.{0}) ⟶ Z} (ha : ∀ m q, a.app m q ∈ (widePart r W).obj m)
  {y : Z _⦋0⦌}

/-- Whether a point of a space of maps is an arrow of the class. -/
def InPart (v : (vertexFibre (overVertex.forget y) a : SSet.{0}) _⦋0⦌) : Prop :=
  W ((r.app _ v.1.1).map (homOfLE (Fin.zero_le (1 : Fin 2))))

/-- The arrow from a vertex to the last one, seen on the restriction to the vertex. -/
theorem inPart_map_iff {m : SimplexCategoryᵒᵖ}
    (τ : (vertexFibre (overVertex.forget y) a : SSet.{0}).obj m) (i : Fin (m.unop.len + 1)) :
    InPart (W := W) (r := r) ((vertexFibre (overVertex.forget y) a : SSet.{0}).map
        (SimplexCategory.const ⦋0⦌ m.unop i).op τ) ↔
      W ((r.app _ τ.1.1).map (homOfLE (Fin.le_last i.castSucc))) := by
  let φ := overVertex.extendLast (SimplexCategory.const ⦋0⦌ m.unop i)
  have key : ∀ (c : ComposableArrows I 1),
      c = (CategoryTheory.nerve I).map φ.op (r.app _ τ.1.1) →
      (W (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) ↔
        W ((r.app _ τ.1.1).map (homOfLE (Fin.le_last i.castSucc)))) := by
    rintro _ rfl
    have hk : ∀ (u v : Fin (m.unop.len + 1 + 1)) (h : u ≤ v), u = i.castSucc → v = Fin.last _ →
        (W ((r.app _ τ.1.1).map (homOfLE h)) ↔
          W ((r.app _ τ.1.1).map (homOfLE (Fin.le_last i.castSucc)))) := by
      rintro _ _ _ rfl rfl
      rfl
    exact hk _ _ (φ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2)))
      (overVertex.extendLast_castSucc _ 0) (overVertex.extendLast_last _)
  exact key _ (NatTrans.naturality_apply r φ.op τ.1.1)

include ha in
theorem forget_mem_widePart {m : SimplexCategoryᵒᵖ}
    (τ : (vertexFibre (overVertex.forget y) a : SSet.{0}).obj m) :
    (overVertex.forget y).app m τ.1 ∈ (widePart r W).obj m := by
  obtain ⟨q, hq⟩ := τ.2
  rw [← hq]
  exact ha m q

variable [W.IsMultiplicative]

include ha in
/-- A simplex of the space of maps lies in the part when all its points are arrows of the
class. -/
theorem mem_widePart_iff {m : SimplexCategoryᵒᵖ}
    (τ : (vertexFibre (overVertex.forget y) a : SSet.{0}).obj m) :
    τ.1.1 ∈ (widePart r W).obj (op ⦋m.unop.len + 1⦌) ↔
      τ ∈ ((vertexFibre (overVertex.forget y) a : SSet.{0}).fullSubcomplex_o
        (InPart (W := W) (r := r))).obj m := by
  refine ⟨fun h i ↦ (inPart_map_iff τ i).2 (h _ _ _), fun h u v huv ↦ ?_⟩
  induction v using Fin.lastCases with
  | last =>
    induction u using Fin.lastCases with
    | last =>
      exact ((r.app _ τ.1.1).map_id (Fin.last _ : Fin (m.unop.len + 1 + 1))).symm ▸ W.id_mem _
    | cast i => exact (inPart_map_iff τ i).1 (h i)
  | cast j =>
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (huv.trans_lt (Fin.castSucc_lt_last j)).ne
    have key : ∀ c : ComposableArrows I m.unop.len,
        c = (CategoryTheory.nerve I).map (overVertex.initialFace m.unop).op (r.app _ τ.1.1) →
        W (c.map (homOfLE (Fin.castSucc_le_castSucc_iff.1 huv))) →
          W ((r.app _ τ.1.1).map (homOfLE huv)) := by
      rintro _ rfl h'
      exact h'
    exact key _ (NatTrans.naturality_apply r (overVertex.initialFace m.unop).op τ.1.1)
      (forget_mem_widePart ha τ i j _)

omit [W.IsMultiplicative] in
/-- The arrows at the ends of an edge of a space of maps are the same up to an identity. -/
theorem inPart_iff_of_edge {v v' : (vertexFibre (overVertex.forget y) a : SSet.{0}) _⦋0⦌}
    (s : Edge v v') : InPart (W := W) (r := r) v ↔ InPart (W := W) (r := r) v' := by
  let c : ComposableArrows I 2 := r.app _ s.edge.1.1
  have hδ : ∀ (i : Fin 2), (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ (SimplexCategory.δ i |>.toOrderHom 0) := fun i ↦ by
    ext k
    fin_cases k
    rfl
  have h₀ : InPart (W := W) (r := r) v ↔ W (c.map (homOfLE (Fin.zero_le (2 : Fin 3)))) := by
    rw [← s.src_eq, SimplicialObject.δ_def, hδ]
    exact inPart_map_iff s.edge 0
  have h₁ : InPart (W := W) (r := r) v' ↔
      W (c.map (homOfLE (Fin.le_last (1 : Fin 3)))) := by
    rw [← s.tgt_eq, SimplicialObject.δ_def, hδ]
    exact inPart_map_iff s.edge 1
  -- the arrow between the two copies of the source is an identity
  have hid : ∀ (d : ComposableArrows I 1) (z : ComposableArrows I 0),
      d = (CategoryTheory.nerve I).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op z →
        ∃ e, d.map (homOfLE (Fin.zero_le (1 : Fin 2))) = eqToHom e := by
    rintro _ z rfl
    exact ⟨rfl, (z.map_id (0 : Fin 1))⟩
  obtain ⟨q, hq⟩ := s.edge.2
  obtain ⟨e, he⟩ : ∃ e, c.map (homOfLE (show (0 : Fin 3) ≤ 1 from Fin.zero_le _)) = eqToHom e := by
    let d : ComposableArrows I 1 := r.app _ ((overVertex.forget y).app _ s.edge.1)
    obtain ⟨e, he⟩ := hid d (r.app _ (yonedaEquiv a)) (by
      show r.app _ _ = _
      rw [← hq, ← NatTrans.naturality_apply r]
      refine congrArg (r.app _) ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply a _ _)
      exact congrArg (a.app _) (eq_of_stdSimplex_zero _ _))
    have key : ∀ d' : ComposableArrows I 1,
        d' = (CategoryTheory.nerve I).map (overVertex.initialFace ⦋1⦌).op c →
        (∀ e, d'.map (homOfLE (Fin.zero_le (1 : Fin 2))) = eqToHom e →
          ∃ e', c.map (homOfLE (show (0 : Fin 3) ≤ 1 from Fin.zero_le _)) = eqToHom e') := by
      rintro _ rfl e h
      exact ⟨e, h⟩
    exact key d (NatTrans.naturality_apply r (overVertex.initialFace ⦋1⦌).op s.edge.1.1) e he
  have hc : c.map (homOfLE (Fin.zero_le (2 : Fin 3))) =
      eqToHom e ≫ c.map (homOfLE (Fin.le_last (1 : Fin 3))) := by
    rw [← he, ← c.map_comp]
    rfl
  rw [h₀, h₁, hc]
  have key : ∀ {A A' B : I} (e : A = A') (g : A' ⟶ B), W (eqToHom e ≫ g) ↔ W g := by
    rintro A _ B rfl g
    rw [eqToHom_refl, Category.id_comp]
  exact key e _

end Fibre

section Equivalences

variable {r} [W.IsMultiplicative]

/-- Every vertex lies in the part. -/
theorem vertex_mem_widePart (z : Z _⦋0⦌) : z ∈ (widePart r W).obj (op ⦋0⦌) :=
  map_mem_of_succ _ fun i ↦ i.elim0

/-- A triangle with short edges in the part lies in it. -/
theorem mem_widePart_two (s : Z _⦋2⦌) (h₀ : Z.δ 0 s ∈ (widePart r W).obj (op ⦋1⦌))
    (h₂ : Z.δ 2 s ∈ (widePart r W).obj (op ⦋1⦌)) : s ∈ (widePart r W).obj (op ⦋2⦌) := by
  refine map_mem_of_succ _ fun j ↦ ?_
  have key : ∀ (k : Fin 3) (c : ComposableArrows I 1),
      c = (CategoryTheory.nerve I).map (SimplexCategory.δ k).op (r.app _ s) →
      W (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) →
      W ((r.app _ s).map (homOfLE ((SimplexCategory.δ k).toOrderHom.monotone
        (Fin.zero_le (1 : Fin 2))))) := by
    rintro k _ rfl h
    exact h
  have h := fun k (hk : Z.δ k s ∈ (widePart r W).obj (op ⦋1⦌)) ↦
    key k _ (NatTrans.naturality_apply r (SimplexCategory.δ k).op s) (hk 0 1 (Fin.zero_le _))
  fin_cases j
  exacts [h 2 h₂, h 0 h₀]

/-- An edge with a composite to an identity lies in the part when the class contains the split
monomorphisms. -/
theorem edge_mem_widePart (hW : ∀ {A B : I} (g : A ⟶ B) (h : B ⟶ A), g ≫ h = 𝟙 A → W g)
    {z z' : Z _⦋0⦌} {e : Edge z z'} {e' : Edge z' z} (t : Edge.CompStruct e e' (Edge.id z)) :
    e.edge ∈ (widePart r W).obj (op ⦋1⦌) := by
  refine map_mem_of_succ _ fun j ↦ ?_
  obtain rfl := Subsingleton.elim j (0 : Fin 1)
  let c : ComposableArrows I 2 := r.app _ t.simplex
  have h₂ : ∀ d : ComposableArrows I 1,
      d = (CategoryTheory.nerve I).map (SimplexCategory.δ (2 : Fin 3)).op c →
      W (c.map (homOfLE (show (0 : Fin 3) ≤ 1 from Fin.zero_le _))) →
        W (d.map (homOfLE (Fin.castSucc_le_succ (0 : Fin 1)))) := by
    rintro _ rfl h
    exact h
  refine h₂ _ ((congrArg (r.app _) t.d₂.symm).trans
    (NatTrans.naturality_apply r (SimplexCategory.δ (2 : Fin 3)).op t.simplex)) ?_
  have h₁ : ∀ (d : ComposableArrows I 1) (d₀ : ComposableArrows I 0),
      d = (CategoryTheory.nerve I).map (SimplexCategory.δ (1 : Fin 3)).op c →
      d = (CategoryTheory.nerve I).map (SimplexCategory.σ (0 : Fin 1)).op d₀ →
      ∃ eq, c.map (homOfLE (show (0 : Fin 3) ≤ 2 from Fin.zero_le _)) = eqToHom eq := by
    rintro d d₀ rfl h
    have h' : ∀ d' : ComposableArrows I 1,
        d' = (CategoryTheory.nerve I).map (SimplexCategory.σ (0 : Fin 1)).op d₀ →
        ∃ eq, d'.map (homOfLE (Fin.zero_le (1 : Fin 2))) = eqToHom eq := by
      rintro _ rfl
      exact ⟨rfl, d₀.map_id (0 : Fin 1)⟩
    obtain ⟨eq, heq⟩ := h' _ h
    exact ⟨eq, heq⟩
  obtain ⟨eq, heq⟩ := h₁ (r.app _ (Edge.id z).edge) (r.app _ z)
    ((congrArg (r.app _) t.d₁.symm).trans
      (NatTrans.naturality_apply r (SimplexCategory.δ (1 : Fin 3)).op t.simplex))
    (NatTrans.naturality_apply r (SimplexCategory.σ (0 : Fin 1)).op z)
  refine hW _ (c.map (homOfLE (show (1 : Fin 3) ≤ 2 from Fin.le_last _)) ≫ eqToHom eq.symm) ?_
  rw [← Category.assoc, ← c.map_comp]
  exact (congrArg (· ≫ eqToHom eq.symm) heq).trans (by simp)

/-- An equivalence is one in the part when the class contains the split monomorphisms. -/
theorem exists_isEquivalenceEdge_widePart
    (hW : ∀ {A B : I} (g : A ⟶ B) (h : B ⟶ A), g ≫ h = 𝟙 A → W g) {z z' : Z _⦋0⦌}
    (e : Edge z z') (he : IsEquivalenceEdge_o e) :
    ∃ e' : Edge (X := (widePart r W : SSet.{0})) ⟨z, vertex_mem_widePart z⟩
      ⟨z', vertex_mem_widePart z'⟩, IsEquivalenceEdge_o e' := by
  obtain ⟨J⟩ := he
  have hf : e.edge ∈ (widePart r W).obj (op ⦋1⦌) := edge_mem_widePart hW J.homInvId
  have hb : J.inv.edge ∈ (widePart r W).obj (op ⦋1⦌) := edge_mem_widePart hW J.invHomId
  refine ⟨Edge.mk ⟨e.edge, hf⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    ⟨{ inv := Edge.mk ⟨J.inv.edge, hb⟩ (Subtype.ext J.inv.src_eq) (Subtype.ext J.inv.tgt_eq)
       homInvId := ?_, invHomId := ?_ }⟩⟩
  · exact Edge.CompStruct.mk ⟨J.homInvId.simplex, mem_widePart_two _
      (J.homInvId.d₀.symm ▸ hb) (J.homInvId.d₂.symm ▸ hf)⟩
      (Subtype.ext J.homInvId.d₂) (Subtype.ext J.homInvId.d₀) (Subtype.ext J.homInvId.d₁)
  · exact Edge.CompStruct.mk ⟨J.invHomId.simplex, mem_widePart_two _
      (J.invHomId.d₀.symm ▸ hf) (J.invHomId.d₂.symm ▸ hb)⟩
      (Subtype.ext J.invHomId.d₂) (Subtype.ext J.invHomId.d₀) (Subtype.ext J.invHomId.d₁)

end Equivalences

variable {r}

/-- A weak equivalence on a space of maps is one on the space of maps in the parts over a class
of arrows. -/
theorem isWeakEquivalence_fibreMap_widePartMap [W.IsMultiplicative]
    (x : (Δ[0] : SSet.{0}) ⟶ widePart p W) (y : (widePart p W : SSet.{0}) _⦋0⦌)
    (h : Canon.IsWeakEquivalence (fibreMap f (x ≫ (widePart p W).ι) y.1)) :
    Canon.IsWeakEquivalence (fibreMap (widePartMap W f r hp) x y) := by
  let g := widePartMap W f r hp
  have ha : ∀ m q, ((x ≫ (widePart p W).ι) ≫ f).app m q ∈ (widePart r W).obj m := fun m q ↦
    (g.app m (x.app m q)).2
  let F := vertexFibre (overVertex.forget (f.app _ y.1)) ((x ≫ (widePart p W).ι) ≫ f)
  let C := (F : SSet.{0}).fullSubcomplex_o (InPart (W := W) (r := r))
  let φ := fibreMap f (x ≫ (widePart p W).ι) y.1
  have hC := Canon.IsWeakEquivalence.fromPreimage_fullSubcomplex (R := InPart (W := W) (r := r)) h
    (fun {_ _} s ↦ inPart_iff_of_edge s)
  let α : (vertexFibre (overVertex.forget y) x : SSet.{0}) ⟶ (C.preimage φ : SSet.{0}) :=
    Subcomplex.lift (Subcomplex.lift ((vertexFibre (overVertex.forget y) x).ι ≫
      overVertex.mapTo (widePart p W).ι y) (by
        rintro m - ⟨τ, rfl⟩
        obtain ⟨q, hq⟩ := τ.2
        exact ⟨q, congrArg Subtype.val hq⟩)) (by
      rintro m - ⟨τ, rfl⟩
      exact (mem_widePart_iff ha _).1 ((mem_widePart_iff_of_comp f r hp _).1 τ.1.1.2))
  let β : (vertexFibre (overVertex.forget (g.app _ y)) (x ≫ g) : SSet.{0}) ⟶ (C : SSet.{0}) :=
    Subcomplex.lift (Subcomplex.lift ((vertexFibre (overVertex.forget (g.app _ y)) (x ≫ g)).ι ≫
      overVertex.mapTo (widePart r W).ι (g.app _ y)) (by
        rintro m - ⟨τ, rfl⟩
        obtain ⟨q, hq⟩ := τ.2
        exact ⟨q, congrArg Subtype.val hq⟩)) (by
      rintro m - ⟨τ, rfl⟩
      exact (mem_widePart_iff ha _).1 τ.1.1.2)
  have hα : IsIso α := by
    have : ∀ m, IsIso (α.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun τ τ' e ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1.1) e :))),
        fun ⟨⟨σ, q, hq⟩, hτ⟩ ↦ ⟨⟨⟨⟨σ.1, (mem_widePart_iff_of_comp f r hp _).2
          ((mem_widePart_iff ha (φ.app m ⟨σ, q, hq⟩)).2 hτ)⟩, Subtype.ext σ.2⟩, q,
            Subtype.ext hq⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hβ : IsIso β := by
    have : ∀ m, IsIso (β.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun τ τ' e ↦ Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1.1.1) e :))),
        fun ⟨⟨σ, q, hq⟩, hτ⟩ ↦ ⟨⟨⟨⟨σ.1, (mem_widePart_iff ha ⟨σ, q, hq⟩).2 hτ⟩,
          Subtype.ext σ.2⟩, q, Subtype.ext hq⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have w : fibreMap g x y ≫ β = α ≫ C.fromPreimage φ := rfl
  refine (Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso β)).1 ?_
  exact (congrArg Canon.IsWeakEquivalence w).mpr
    ((Canon.IsWeakEquivalence.of_isIso α).comp hC)

end SSet
