import Canon.Lemmas.BordismPresentation.StringNet.Moves.ClosedBlock
import Canon.Lemmas.StringNet.VertexUnbundle

/-!
# The unit strand of an unbundled graph closed

Closing the legs on the unit strand of the unbundled graph gives back the vertices of the graph
dual to the map with the vertex erased.

## Main result

* `BordismPresentation.StringNets.unbundleVertex_comp_closeEnds`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet (lineObj castLine)
open _root_.StringNet (signed signedMap sides isMerged isSecondHalf unbundleColour unbundleIso
  mergeUnitIso unitOr)

universe v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A merged unit colour is the other colour by the unitor. -/
theorem mergeUnitIso_trans_heq : ∀ (a b₁ b₂ : Bool) (P Q R : C) (h₁ : b₁ = false)
    (h₂ : a = true → b₂ = true) (e : P = R),
    (a = true → HEq (mergeUnitIso a b₁ b₂ P Q h₁ h₂ ≪≫ eqToIso e).hom (ρ_ R).hom ∧
      HEq (mergeUnitIso a b₁ b₂ P Q h₁ h₂ ≪≫ eqToIso e).inv (ρ_ R).inv) ∧
    (a = false → HEq (mergeUnitIso a b₁ b₂ P Q h₁ h₂ ≪≫ eqToIso e).hom (𝟙 R) ∧
      HEq (mergeUnitIso a b₁ b₂ P Q h₁ h₂ ≪≫ eqToIso e).inv (𝟙 R))
  | true, false, true, _, _, _, _, _, rfl =>
    ⟨fun _ => ⟨heq_of_eq (Category.comp_id _), heq_of_eq (Category.id_comp _)⟩,
      fun h => (nomatch h)⟩
  | false, false, _, _, _, _, _, _, rfl =>
    ⟨fun h => (nomatch h),
      fun _ => ⟨heq_of_eq (Category.comp_id _), heq_of_eq (Category.id_comp _)⟩⟩
  | true, false, false, _, _, _, _, h, _ => absurd (h rfl) Bool.false_ne_true
  | _, true, _, _, _, _, h, _, _ => nomatch h

variable [RightRigidCategory C]

/-- A letter kept on its own. -/
theorem dropBlock_keep {P W : C} (b : Bool) {a : C × Bool} (ha : a = (P, b)) {b₁ : Bool}
    (hb₁ : b₁ = false) (d₁ : signed a.2 a.1 ⟶ 𝟙_ C) (β : P ⟶ W) (γ : W ⟶ P) (hW : W = P)
    (hβ : HEq β (𝟙 P)) (hγ : HEq γ (𝟙 P)) (e : signed b W = signed a.2 a.1)
    (k : cond b₁ ([] : List (C × Bool)) [a] = [(P, b)]) :
    signedMap b β γ ≫ eqToHom e ≫ (ρ_ _).inv ≫
        dropCons b₁ a d₁ (𝟙 (lineObj ([] : List (C × Bool)))) ≫ castLine k =
      (ρ_ (signed b P)).inv := by
  subst ha hb₁ hW
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq hγ
  have h : signedMap b (𝟙 W) (𝟙 W) = 𝟙 (signed b W) := by
    cases b
    · exact rightAdjointMate_id
    · rfl
  simp [h, dropCons, castLine]

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}
  {base : F → D} {base' : F' → D'}

omit [RightRigidCategory C] in
/-- The colours of the unbundled graph. -/
theorem unbundleColour_eq (h : M.IsVertexErasure M' ι d) (X : E' → C) (e : E) :
    unbundleColour h o' X e = if isSecondHalf h o' e then 𝟙_ C else X (h.edgeMap e) := by
  unfold unbundleColour
  cases isSecondHalf h o' e <;> rfl

omit [RightRigidCategory C] in
/-- The unbundling isomorphism at an end of the merged edge and elsewhere. -/
theorem unbundleIso_heq (h : M.IsVertexErasure M' ι d) (X : E' → C) (e : E') :
    (isMerged M ι d (_root_.StringNet.posDart M' o' e) = true →
      HEq (unbundleIso h o' X e).hom (ρ_ (X e)).hom ∧
        HEq (unbundleIso h o' X e).inv (ρ_ (X e)).inv) ∧
    (isMerged M ι d (_root_.StringNet.posDart M' o' e) = false →
      HEq (unbundleIso h o' X e).hom (𝟙 (X e)) ∧ HEq (unbundleIso h o' X e).inv (𝟙 (X e))) :=
  mergeUnitIso_trans_heq _ _ _ _ _ _ _ _ _

/-- Which legs of a side are on the second half of the merged edge. -/
theorem isSecondHalf_sides (h : M.IsVertexErasure M' ι d) (x : D') :
    (isMerged M ι d x = false → isSecondHalf h o' (M.edge (ι x)) = false) ∧
    (isMerged M ι d x = true →
      isSecondHalf h o' (M.edge (ι x)) = (!o'.1 x) ∧
        isSecondHalf h o' (M.edge ((M.rot⁻¹ * M.flip) (ι x))) = o'.1 x) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rw [← (_root_.StringNet.isMerged_posDart_of_isMerged_eq_false (o' := o') h hx).2]
    exact _root_.StringNet.isSecondHalf_edge_posDart h o' _
  have hx' := (_root_.StringNet.isMerged_eq_true_iff x).1 hx
  have h1 := _root_.StringNet.isSecondHalf_edge_posDart h o' (M'.edge x)
  have h2 := _root_.StringNet.isSecondHalf_edge_faceStep h o' (e := M'.edge x)
  cases hb : o'.1 x with
  | true =>
    rw [_root_.StringNet.posDart_edge_of_pos M' o' hb] at h1 h2
    exact ⟨h1, h2 hx⟩
  | false =>
    rw [_root_.StringNet.posDart_edge_of_neg M' o' hb] at h1 h2
    have e1 := h.faceStep_eq_flip x hx'
    have e2 := h.faceStep_eq_flip (M'.flip x) (h.flip_eq_or x hx')
    rw [M'.flip_flip] at e2
    have h3 := h2 ((_root_.StringNet.isMerged_flip h x).trans hx)
    rw [e2, M.edge_flip_eq] at h3
    refine ⟨h3, ?_⟩
    rw [e1, M.edge_flip_eq]
    exact h1

/-- **The unit strand of an unbundled graph closed.** -/
theorem unbundleVertex_comp_closeEnds (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E' → C)
    (ψ : ∀ f : F', 𝟙_ C ⟶ _root_.StringNet.boundaryWord M' o' base' X f)
    (δ : ∀ y : D, signed (o.1 y) (unbundleColour h o' X (M.edge y)) ⟶ 𝟙_ C)
    (hδ : ∀ y, isSecondHalf h o' (M.edge y) = true →
      HEq (δ y) (_root_.StringNet.signedUnitIso (C := C) (o.1 y)).hom) (f : F') :
    HEq (_root_.StringNet.unbundleVertex h ho hbase hbase' X ψ (M.face (ι (base' f))) ≫
        closeEnds (fun y => (unbundleColour h o' X (M.edge y), o.1 y))
          (fun y => isSecondHalf h o' (M.edge y)) δ
          (_root_.StringNet.walk M (base (M.face (ι (base' f))))))
      (ψ f) := by
  set g : D → C × Bool := fun y => (unbundleColour h o' X (M.edge y), o.1 y) with hg
  set p : D → Bool := fun y => isSecondHalf h o' (M.edge y) with hp
  have hXt : ∀ x : D', ∀ y, h.edgeMap (M.edge y) = M'.edge x → p y = false →
      o.1 y = o'.1 x → g y = (X (M'.edge x), o'.1 x) := fun x y h1 h2 h3 => by
    simp only [hg, h3, unbundleColour_eq, h1]
    rw [show isSecondHalf h o' (M.edge y) = false from h2]
    rfl
  have hXu : ∀ (b : Bool) y, p y = true → o.1 y = b → g y = ((𝟙_ C), b) := fun b y h2 h3 => by
    simp only [hg, h3, unbundleColour_eq]
    rw [show isSecondHalf h o' (M.edge y) = true from h2]
    rfl
  have hstep : ∀ x : D', isMerged M ι d x = true →
      h.edgeMap (M.edge ((M.rot⁻¹ * M.flip) (ι x))) = M'.edge x := fun x hx =>
    _root_.StringNet.edgeMap_edge_faceStep_of_isMerged h hx
  have hpd : ∀ x : D', isMerged M ι d (_root_.StringNet.posDart M' o' (M'.edge x)) =
      isMerged M ι d x := fun x => by
    cases hb : o'.1 x with
    | true => rw [_root_.StringNet.posDart_edge_of_pos M' o' hb]
    | false =>
      rw [_root_.StringNet.posDart_edge_of_neg M' o' hb, _root_.StringNet.isMerged_flip h]
  have hkept : ∀ x, keptLine g p (sides M (isMerged M ι d x) (ι x)) =
      [(X (M'.edge x), o'.1 x)] := fun x => by
    cases hx : isMerged M ι d x with
    | false =>
      have h0 : p (ι x) = false := (isSecondHalf_sides h x).1 hx
      simp [sides, keptLine, h0, hXt x _ (h.edgeMap_edge x) h0 (ho x).symm]
    | true =>
      obtain ⟨h1, h2⟩ := (isSecondHalf_sides (o' := o') h x).2 hx
      have h3 := _root_.StringNet.apply_faceStep_of_isMerged h ho hx
      cases hb : o'.1 x with
      | true =>
        have p1 : p (ι x) = false := h1.trans (by simp [hb])
        have p2 : p ((M.rot⁻¹ * M.flip) (ι x)) = true := h2.trans hb
        simp only [sides, keptLine, p1, p2, hXt x _ (h.edgeMap_edge x) p1 (ho x).symm, hb, cond]
      | false =>
        have p1 : p (ι x) = true := h1.trans (by simp [hb])
        have p2 : p ((M.rot⁻¹ * M.flip) (ι x)) = false := h2.trans hb
        simp only [sides, keptLine, p1, p2, hXt x _ (hstep x hx) p2 h3, hb, cond]
  have hblock : ∀ x, signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
      (unbundleIso h o' X (M'.edge x)).hom ≫
        (_root_.StringNet.legIso h ho (unbundleColour h o' X) x).inv ≫
          closeEnds g p δ (sides M (isMerged M ι d x) (ι x)) ≫ castLine (hkept x) =
      (ρ_ (signed (o'.1 x) (X (M'.edge x)))).inv := fun x => by
    have key : ∀ (a b : Bool) (ha : isMerged M ι d x = a) (hb : o'.1 x = b)
        (k : keptLine g p (sides M a (ι x)) = [(X (M'.edge x), b)]),
        signedMap b (unbundleIso h o' X (M'.edge x)).inv (unbundleIso h o' X (M'.edge x)).hom ≫
          (_root_.StringNet.legIsoAux h ho (unbundleColour h o' X) x a b ha hb).inv ≫
            closeEnds g p δ (sides M a (ι x)) ≫ castLine k =
        (ρ_ (signed b (X (M'.edge x)))).inv := by
      intro a b ha hb k
      cases a with
      | false =>
        obtain ⟨hh, hi⟩ := (unbundleIso_heq h X (M'.edge x)).2 ((hpd x).trans ha)
        have h0 : p (ι x) = false := (isSecondHalf_sides h x).1 ha
        have hW := _root_.StringNet.eraseVertexColour_edge_of_isMerged_eq_false (o' := o') h
          (unbundleColour h o' X) ha
        have hg0 := hXt x _ (h.edgeMap_edge x) h0 (ho x).symm
        rw [hb] at hg0
        exact (congrArg (signedMap b _ _ ≫ ·) (Category.assoc _ _ _)).trans
          (dropBlock_keep b hg0 h0 (δ (ι x)) _ _
            (hW.trans (congrArg Prod.fst hg0)) hi hh
            (show signed b _ = signed (o.1 (ι x)) _ by rw [hW, ← ho, hb]) k)
      | true =>
        obtain ⟨hh, hi⟩ := (unbundleIso_heq h X (M'.edge x)).1 ((hpd x).trans ha)
        obtain ⟨h1, h2⟩ := (isSecondHalf_sides (o' := o') h x).2 ha
        have h3 := _root_.StringNet.apply_faceStep_of_isMerged h ho ha
        rw [hb] at h1 h2
        cases b with
        | true =>
          exact (congrArg (signedMap true _ _ ≫ ·) (Category.assoc _ _ _)).trans
            (dropBlock_keep_drop ((hXt x _ (h.edgeMap_edge x) h1 (ho x).symm).trans
              (by rw [hb])) (hXu true _ h2 (h3.trans hb)) h1 h2 (δ (ι x)) _
              ((hδ _ h2).trans (by rw [h3.trans hb]; rfl)) _ hi
              ((_root_.StringNet.eraseVertexColour_edge_of_pos _ ha hb).trans
                (show _ = signed (o.1 (ι x)) _ ⊗ signed (o.1 ((M.rot⁻¹ * M.flip) (ι x))) _ by
                  rw [h3, ← ho, hb]; rfl)) k)
        | false =>
          have hP := (hXt x _ (hstep x ha) h2 h3).trans (by rw [hb] :
            (X (M'.edge x), o'.1 x) = (X (M'.edge x), false))
          have hQ := hXu false _ h1 ((ho x).symm.trans hb)
          exact (congrArg (signedMap false _ _ ≫ ·) ((Category.assoc _ _ _).trans
              ((Category.assoc _ _ _).trans (Category.assoc _ _ _)))).trans
            (dropBlock_drop_keep (congrArg Prod.fst hP) (congrArg Prod.fst hQ) hQ hP h1 h2 _
              (δ ((M.rot⁻¹ * M.flip) (ι x))) ((hδ _ h1).trans
                (by rw [(ho x).symm.trans hb]; rfl)) _ hh
              (congrArg (fun W : C => (Wᘁ : C))
                (_root_.StringNet.eraseVertexColour_edge_of_neg h _ ha hb))
              (show _ = signed (o.1 (ι x)) _ ⊗ signed (o.1 ((M.rot⁻¹ * M.flip) (ι x))) _ by
                rw [h3, ← ho, hb]; rfl)
              (_root_.StringNet.eraseVertexColour_edge_of_neg h _ ha hb) k)
    exact key _ _ rfl rfl _
  rw [_root_.StringNet.unbundleVertex_apply]
  obtain ⟨e, e', he⟩ := listMap_blockIso_closeEnds g p δ
    (fun x => sides M (isMerged M ι d x) (ι x))
    (fun x => _root_.StringNet.legIso h ho (unbundleColour h o' X) x)
    (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
      (unbundleIso h o' X (M'.edge x)).hom)
    (fun x => (X (M'.edge x), o'.1 x)) hkept (fun _ => rfl)
    (fun x => (hblock x).trans (Category.id_comp _).symm)
    (_root_.StringNet.walk M' (base' f))
  have key : ∀ {A B : C} {l l' : List D} (u : A ⟶ B) (hl : l = l')
      (v : B ⟶ listObj (fun y => signed (g y).2 (g y).1) l'),
      HEq ((u ≫ v ≫ (castIso (fun y => signed (g y).2 (g y).1) hl).inv) ≫ closeEnds g p δ l)
        (u ≫ v ≫ closeEnds g p δ l') := by
    intro A B l l' u hl v
    subst hl
    simp
  simp only [_root_.StringNet.wordIso, Iso.trans_inv, ← Category.assoc]
  refine HEq.trans ?_ (b := ψ f ≫ eqToHom e') (comp_eqToHom_heq _ _)
  rw [← he]
  simp only [Category.assoc]
  have k2 := key (ψ f) ((congrArg (_root_.StringNet.walk M) (hbase f)).trans
    (_root_.StringNet.walk_eq_flatMap_sides h (base' f)))
    (listMap (fun x => signedMap (o'.1 x) (unbundleIso h o' X (M'.edge x)).inv
      (unbundleIso h o' X (M'.edge x)).hom) (_root_.StringNet.walk M' (base' f)) ≫
      (blockIso _ (fun x => _root_.StringNet.legIso h ho (unbundleColour h o' X) x)
        (_root_.StringNet.walk M' (base' f))).inv)
  simp only [Category.assoc] at k2
  refine k2.trans ?_
  simp only [← Category.assoc]
  exact (comp_eqToHom_heq _ _).symm

end BordismPresentation.StringNets
